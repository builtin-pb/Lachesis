import Tests.Decided
import Proofs.Kit.LemLast

/-! # A vector read by elements, a live mbarrier read whole, and an atomic's size

`Clean.lean` restated over the one event type, each program decided over every execution
(`Prog.Executes`) of every complete run, its events listed by what they are (`ev_cases`, as in `Decided.lean`):

* `Vec.race_free`: a strong `st.relaxed.gpu.global.v2.u32` and another CTA's two strong `ld.relaxed.gpu.global.u32`,
  one per element, race in no execution of any complete run: a vector access is one access per element (S:6857–6860),
  so each load has the footprint of the element it reads, the two are morally strong (S:7097–7108), and morally strong
  accesses do not race (S:7116–7119). A reading of footprints as whole instructions (the store's eight bytes against
  each load's four) would call this a mixed-size race.
* `LiveLoad.invalid`: `litmus/mbarrier/live-barrier-ordinary-load.litmus` (expect `bad`): `mbarrier.init` then
  `ld.volatile.shared.b64` of the object: in every admitted execution the load reads the object's bytes from the
  `init` (both cover the object's eight bytes, S:28760–28775), so it returns the object's state, on which a load
  returning to the registers is undefined (S:28749–28750, `Op.defined`): `Invalid`.
* `Trunc.cas_swaps`: an `atom.cas.b32` comparing with 0 swaps on an old value `2 ^ 32`, whose four bytes are zero: its
  update on the old value `num (2 ^ 32)` is the swap's (`Upd.eval`).

a check decided `Vec.race_free` through `LemFoot.lean`'s `race_free_of_pairs`, a `decide` over one execution's part
table (`P.info runs₀`, `memOf`, `OverlapOf`, `atomicOf`); the model has no part table (an execution is any `G` with
`Prog.Executes`), so the pairs are decided here event by event (`ev_cases`). -/

namespace Lachesis.Clean

open Lachesis Lachesis.Exec Lachesis.Decided

set_option linter.unusedSectionVars false

/-! ## A vector store read by element loads

`grid 2`; `.global .align 8 .u32 x[2]`; thread 0 of CTA 0: `mov.u32 %r0, 1;
st.relaxed.gpu.global.v2.u32 [x], {%r0, %r0}`; thread 0 of CTA 1: `ld.relaxed.gpu.global.u32 %r1, [x];
ld.relaxed.gpu.global.u32 %r2, [x+4]`. Expect clean (no race). -/

namespace Vec

/-- The eight bytes of `x`. -/
inductive Loc
  | x (i : Fin 8)
  deriving DecidableEq

instance : Inhabited Loc := ⟨.x 0⟩

/-- The byte address `n` names where it is aligned to `al` (S:5611–5614): `x` at addresses 0–7. -/
def locate (al n : Nat) : Option Loc := if n % al ≠ 0 then none else if h : n < 8 then some (.x ⟨n, h⟩) else none

/-- `x[0]`'s bytes and `x[1]`'s, in order of significance. -/
def lo : List Loc := [.x 0, .x 1, .x 2, .x 3]
def hi : List Loc := [.x 4, .x 5, .x 6, .x 7]

/-- `%r0`, `%r1`, `%r2`. -/
abbrev Reg := Fin 3

def code (t : Fin 2) : List (Instr Reg) :=
  if t = 0 then [.alu .mov 0 [.imm 1], .st (.strong .relaxed .gpu) (.sp .global) 4 (.imm 0) [.reg 0, .reg 0], .exit]
  else [.ld (.strong .relaxed .gpu) (.sp .global) 4 [1] (.imm 0), .ld (.strong .relaxed .gpu) (.sp .global) 4 [2] (.imm 4), .exit]

def env (t : Fin 2) : Env Reg Loc :=
  { code := (code t).map (none, ·), tid := 0, locate := fun _ => locate, round := fun _ => default, wgLanes := 1,
    ctaSize := 1, cluSize := 1, leader := fun _ => 0, policy := cachePolicies.contains, bar := fun _ => default, meet := fun _ _ => default }

def P : Prog (Fin 2) (Fin 2) Unit Loc Reg :=
  { env, cta := id, clu := fun _ => (), init := fun _ => .num 0, space := fun _ => .global, home := fun _ => 0,
    answer := fun _ => none }

def recs0 : List (StepOut Loc) :=
  [⟨[], []⟩, ⟨[[.acc ⟨lo, .write (.strong .relaxed .gpu) 1⟩, .acc ⟨hi, .write (.strong .relaxed .gpu) 1⟩]], []⟩,
   ⟨[[.exit]], []⟩]

def recs1 (v w : Val) : List (StepOut Loc) :=
  [⟨[[.acc ⟨lo, .read (.strong .relaxed .gpu) .ret v⟩]], []⟩, ⟨[[.acc ⟨hi, .read (.strong .relaxed .gpu) .ret w⟩]], []⟩,
   ⟨[[.exit]], []⟩]

theorem thread0 {rs : List (StepOut Loc)} {s : TState Reg} (g0 : Run (env 0) (env 0).start rs s)
    (hx : Exited (env 0) s) : rs = recs0 := by
  obtain ⟨r, rs, hrs, s1, h1, g1⟩ := run_cons g0 hx (by rfl); subst hrs; clear g0
  obtain ⟨rfl, -, rfl⟩ := valid_alu (by rfl) h1
  obtain ⟨r, rs, hrs, s1, h1, g2⟩ := run_cons g1 hx (by rfl); subst hrs; clear g1
  obtain ⟨_, _, h1⟩ := valid_line (by rfl) h1
  obtain ⟨rfl, rfl⟩ := Instr.step_st h1 (show (env 0).elems (.sp .global) 4 2 0 = some [lo, hi] by decide)
  obtain ⟨r, rs, hrs, s1, h1, g3⟩ := run_cons g2 hx (by rfl); subst hrs; clear g2
  obtain ⟨rfl, rfl⟩ := valid_exit (by rfl) h1
  obtain ⟨rfl, -⟩ := run_exited g3 (by rfl)
  simp [recs0, TState.num, TState.val, TState.set, TState.adv, AluOp.apply]

theorem thread1 {rs : List (StepOut Loc)} {s : TState Reg} (g0 : Run (env 1) (env 1).start rs s)
    (hx : Exited (env 1) s) : ∃ v w, rs = recs1 v w := by
  obtain ⟨r, rs, hrs, s1, h1, g1⟩ := run_cons g0 hx (by rfl); subst hrs; clear g0
  obtain ⟨l, v, n, rfl, hl, -, rfl⟩ := valid_ld (by rfl) h1
  obtain rfl := bytes_of hl (show (env 1).bytes (.sp .global) 4 4 0 = some lo by decide)
  obtain ⟨r, rs, hrs, s1, h1, g2⟩ := run_cons g1 hx (by rfl); subst hrs; clear g1
  obtain ⟨l, w, n', rfl, hl, -, rfl⟩ := valid_ld (by rfl) h1
  obtain rfl := bytes_of hl (show (env 1).bytes (.sp .global) 4 4 4 = some hi by decide)
  obtain ⟨r, rs, hrs, s1, h1, g3⟩ := run_cons g2 hx (by rfl); subst hrs; clear g2
  obtain ⟨rfl, rfl⟩ := valid_exit (by rfl) h1
  obtain ⟨rfl, -⟩ := run_exited g3 (by rfl)
  exact ⟨v, w, rfl⟩

def runsV (v w : Val) : Fin 2 → List (StepOut Loc) := fun t => if t = 0 then recs0 else recs1 v w

theorem runs_eq {runs : Fin 2 → List (StepOut Loc)} (hc : P.Complete runs) : ∃ v w, runs = runsV v w := by
  obtain ⟨s0, g0, x0⟩ := hc.run (Prog.not_cancels fun _ => rfl) 0
  obtain ⟨s1, g1, x1⟩ := hc.run (Prog.not_cancels fun _ => rfl) 1
  obtain ⟨v, w, hv⟩ := thread1 g1 x1
  refine ⟨v, w, funext fun t => ?_⟩
  fin_cases t
  · exact thread0 g0 x0
  · exact hv

theorem no_unit (v w : Val) (t : Fin 2) (i : Nat) (r : StepOut Loc) (h : (runsV v w t)[i]? = some r) : r.unit = [] := by
  have : ∀ r ∈ runsV v w t, r.unit = [] := by fin_cases t <;> simp [runsV, recs0, recs1]
  exact this r (List.mem_of_getElem? h)

section
variable {v w : Val} {E : Type} {G : Exec (ids (Fin 2) (Fin 2) Unit Loc) E} {name : E → Name (Fin 2) Loc}
  (hn : ∀ e, P.evAt (runsV v w) (name e) = some ((G.ev e).mapE name))
include hn

/-- What each event is: an initial value, a store element, a load, or an exit. -/
theorem ev_cases (e : E) : (∃ l, G.ev e = .init l (.num 0)) ∨
    G.ev e = .own 0 (0, 1) 0 (.acc ⟨lo, .write (.strong .relaxed .gpu) 1⟩) ∨
    G.ev e = .own 0 (0, 1) 0 (.acc ⟨hi, .write (.strong .relaxed .gpu) 1⟩) ∨ G.ev e = .own 0 (0, 2) 0 .exit ∨
    G.ev e = .own 1 (1, 0) 0 (.acc ⟨lo, .read (.strong .relaxed .gpu) .ret v⟩) ∨
    G.ev e = .own 1 (1, 1) 0 (.acc ⟨hi, .read (.strong .relaxed .gpu) .ret w⟩) ∨ G.ev e = .own 1 (1, 2) 0 .exit := by
  rcases Prog.name_cases hn (no_unit v w) e with ⟨l, -, he⟩ | ⟨t, i, k, j, y, -, hy, he⟩
  · exact .inl ⟨l, he⟩
  · unfold ownAt at hy
    fin_cases t <;> rcases i with _ | _ | _ | i <;> rcases k with _ | _ | k <;> rcases j with _ | _ | j <;>
      simp [runsV, recs0, recs1] at hy <;> subst hy <;> simp [he]

/-- **No conflicting pair is unordered and plain**: any two of the program's accesses that overlap, one writing, are
an element of the store and the load of that element, of one footprint and strong at `.gpu` scope: morally strong. -/
theorem atomic_of {a b : E} {l : Loc} (ma : G.IsMemOp a) (mb : G.IsMemOp b) (ia : ¬G.IsInit a) (ib : ¬G.IsInit b)
    (hla : G.In a l) (hlb : G.In b l) (hw : G.Writes a ∨ G.Writes b) : G.AtomicWith a b := by
  have ms : ∀ {fp : List Loc} {x y : Op Empty .thread} {ta tb : Fin 2} {ra rb : Fin 2 × Nat} {ka kb : Nat},
      G.ev a = .own ta ra ka (.acc ⟨fp, x⟩) → G.ev b = .own tb rb kb (.acc ⟨fp, y⟩) → x.scope? = some .gpu →
      y.scope? = some .gpu → G.AtomicWith a b := fun ha hb hx hy =>
    (MorallyStrong.of_acc ha hb (.inr ⟨by simp [Exec.ScopeIncludes, Exec.scope?, ha, hx, Exec.acc?],
      by simp [Exec.ScopeIncludes, Exec.scope?, hb, hy, Exec.acc?]⟩)
      (by rintro v rfl; cases hx) (by rintro v rfl; cases hy)).atomic
  rcases ev_cases hn a with ⟨l', ea⟩ | ea | ea | ea | ea | ea | ea <;>
    rcases ev_cases hn b with ⟨l'', eb⟩ | eb | eb | eb | eb | eb | eb <;>
    first
    | exact (ia ⟨_, _, ea⟩).elim
    | exact (ib ⟨_, _, eb⟩).elim
    | exact ms ea eb rfl rfl
    | (simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, ea, eb] at ma mb; done)
    | (simp [Exec.Writes, Exec.acc?, ea, eb, Op.writes] at hw; done)
    | (simp [Exec.In, Exec.fp, Ev.fp, ea, eb, lo, hi] at hla hlb; rcases hla with rfl | rfl | rfl | rfl <;>
        simp at hlb)

end

/-- **A vector store read element by element does not race**: no execution of any complete run has a data race. -/
theorem race_free {runs : Fin 2 → List (StepOut Loc)} (hc : P.Complete runs) {E : Type}
    {G : Exec (ids (Fin 2) (Fin 2) Unit Loc) E} (hx : P.Executes runs G) : ¬G.Race := by
  obtain ⟨v, w, rfl⟩ := runs_eq hc
  obtain ⟨name, -, -, hn, -⟩ := hx
  rintro ⟨l, a, b, hw, mb, ia, ib, hla, hlb, -, hat, -⟩
  exact hat (atomic_of hn (.inr hw) mb ia ib hla hlb (.inl hw))

end Vec

/-! ## `live-barrier-ordinary-load`

`.shared .align 8 .b64 bar`; `mbarrier.init.shared::cta.b64 [bar], 1; ld.volatile.shared.b64 %rd2, [bar]`, the
volatile load a relaxed one at system scope (S:6983–6985), decoded at the model's widest scope, `.gpu` (one GPU). Expect
`bad` (S:28749–28750). -/

namespace LiveLoad

inductive Loc
  | bar (i : Fin 8)
  deriving DecidableEq

instance : Inhabited Loc := ⟨.bar 0⟩

/-- The byte address `n` names where it is aligned to `al` (S:5611–5614): `bar` at addresses 0–7. -/
def locate (al n : Nat) : Option Loc := if n % al ≠ 0 then none else if h : n < 8 then some (.bar ⟨n, h⟩) else none

abbrev Reg := Fin 1

def code : List (Instr Reg) :=
  [.mbInit (.imm 0) (.imm 1), .ld (.strong .relaxed .gpu) (.sp .shared) 8 [0] (.imm 0), .exit]

def env (_ : Fin 1) : Env Reg Loc :=
  { code := code.map (none, ·), tid := 0, locate := fun _ => locate, round := fun _ => default, wgLanes := 1,
    ctaSize := 1, cluSize := 1, leader := fun _ => 0, policy := cachePolicies.contains, bar := fun _ => default, meet := fun _ _ => default }

def P : Prog (Fin 1) Unit Unit Loc Reg :=
  { env, cta := fun _ => (), clu := fun _ => (), init := fun _ => .leftover, space := fun _ => .shared,
    home := fun _ => (), answer := fun _ => none }

def b8 : List Loc := [.bar 0, .bar 1, .bar 2, .bar 3, .bar 4, .bar 5, .bar 6, .bar 7]

/-- The `init`'s count. -/
def one : MbCount := ⟨1, by decide⟩

def recs (v : Val) : List (StepOut Loc) :=
  [⟨[[.acc ⟨b8, .fresh one⟩]], []⟩, ⟨[[.acc ⟨b8, .read (.strong .relaxed .gpu) .ret v⟩]], []⟩, ⟨[[.exit]], []⟩]

theorem thread {rs : List (StepOut Loc)} {s : TState Reg} (g0 : Run (env 0) (env 0).start rs s) (hx : Exited (env 0) s) :
    ∃ v, rs = recs v := by
  have h8 : (env 0).bytes (.sp .shared) 8 8 0 = some b8 := by decide
  obtain ⟨r, rs, hrs, s1, h1, g1⟩ := run_cons g0 hx (by rfl); subst hrs; clear g0
  obtain ⟨l, c, rfl, hl, hcnt, rfl⟩ := valid_mbInit (by rfl) h1
  obtain rfl := bytes_of hl h8
  obtain rfl : c = one := Option.some.inj (hcnt.symm.trans rfl)
  obtain ⟨r, rs, hrs, s1, h1, g2⟩ := run_cons g1 hx (by rfl); subst hrs; clear g1
  obtain ⟨l, v, n, rfl, hl, -, rfl⟩ := valid_ld (by rfl) h1
  obtain rfl := bytes_of hl h8
  obtain ⟨r, rs, hrs, s1, h1, g3⟩ := run_cons g2 hx (by rfl); subst hrs; clear g2
  obtain ⟨rfl, rfl⟩ := valid_exit (by rfl) h1
  obtain ⟨rfl, -⟩ := run_exited g3 (by rfl)
  exact ⟨v, rfl⟩

def runsL (v : Val) : Fin 1 → List (StepOut Loc) := fun _ => recs v

theorem no_unit (v : Val) (t : Fin 1) (i : Nat) (r : StepOut Loc) (h : (runsL v t)[i]? = some r) : r.unit = [] := by
  have : ∀ r ∈ runsL v t, r.unit = [] := by simp [runsL, recs]
  exact this r (List.mem_of_getElem? h)

section
variable {v : Val} {E : Type} {G : Exec (ids (Fin 1) Unit Unit Loc) E} {name : E → Name (Fin 1) Loc}
  (hn : ∀ e, P.evAt (runsL v) (name e) = some ((G.ev e).mapE name))
include hn

/-- What each event is, by its name: an initial value, the `init`, the load, the exit. -/
theorem ev_cases (e : E) : (∃ l, G.ev e = .init l .leftover) ∨
    (name e = .own 0 0 0 0 ∧ G.ev e = .own 0 (0, 0) 0 (.acc ⟨b8, .fresh one⟩)) ∨
    G.ev e = .own 0 (0, 1) 0 (.acc ⟨b8, .read (.strong .relaxed .gpu) .ret v⟩) ∨ G.ev e = .own 0 (0, 2) 0 .exit := by
  rcases Prog.name_cases hn (no_unit v) e with ⟨l, -, he⟩ | ⟨t, i, k, j, y, hne, hy, he⟩
  · exact .inl ⟨l, he⟩
  · unfold ownAt at hy
    fin_cases t
    rcases i with _ | _ | _ | i <;> rcases k with _ | _ | k <;> rcases j with _ | j <;>
      simp [runsL, recs] at hy <;> subst hy <;> simp [he, hne]

/-- **A plain load of a live mbarrier object is undefined**: in every admitted execution the load reads the object's
bytes from the `init` (`LemLast.reads_last`: the `init` is the only other write and causally before it), so it returns
the object's state (`Returns`), on which a load returning to the registers is undefined (S:28749–28750). -/
theorem invalid_of (hinj : Function.Injective name) (hcov : ∀ n, (P.evAt (runsL v) n).isSome → ∃ e, name e = n)
    (hro : G.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2) (h : G.Admitted) : G.Invalid := by
  obtain ⟨ini, hini⟩ := hcov (.own 0 0 0 0) rfl
  obtain ⟨ld, hld⟩ := hcov (.own 0 1 0 0) rfl
  have eini : G.ev ini = .own 0 (0, 0) 0 (.acc ⟨b8, .fresh one⟩) := Prog.ev_own hn hini rfl
  have eld : G.ev ld = .own 0 (0, 1) 0 (.acc ⟨b8, .read (.strong .relaxed .gpu) .ret v⟩) := Prog.ev_own hn hld rfl
  have rld : G.Reads ld := by simp [Exec.Reads, Exec.acc?, eld, Op.reads]
  have cause : G.Cause ini ld :=
    h.base_cause (CausalPo.base (.of (Prog.po_own hro eini eld (.inl (by decide)))
      (by simp [Exec.tcgen05, Exec.tcAfterFence, eini, eld]))) (proxy_own eini) (proxy_own eld)
  obtain ⟨w, hrf⟩ := h.wf.rf_total ld (.bar 0) rld (by simp [Exec.In, Exec.fp, Ev.fp, eld, b8])
  obtain rfl := LemLast.reads_last (x := ini) h hrf (not_init_own eld)
    (by simp [Exec.Writes, Exec.acc?, eini, Op.writes]) (by simp [Exec.In, Exec.fp, Ev.fp, eini, b8])
    (not_init_own eini) (ne_of_ev eini eld (by simp)) cause fun w' hw' _ hi hne _ => by
      rcases ev_cases hn w' with ⟨l, he⟩ | ⟨hnw, -⟩ | he | he
      · exact (hi ⟨_, _, he⟩).elim
      · exact (hne (hinj (hnw.trans hini.symm))).elim
      · simp [Exec.Writes, Exec.acc?, he, Op.writes] at hw'
      · simp [Exec.Writes, Exec.acc?, he] at hw'
  have ho := (h.wf.rv_wf ld rld).obj_of hrf (by simp [Exec.wv, eini, Val.obj, Exec.acc?])
  have hrv : G.rv ld = v := by simp [Exec.rv, eld, Op.rv?, Exec.acc?]
  refine .inl ⟨ld, ⟨.thread, .read (.strong .relaxed .gpu) .ret v⟩, by simp [Exec.acc?, eld], ?_⟩
  simp only [Op.defined, Bool.not_eq_false']
  rwa [← hrv]

end

/-- Every admitted execution of every complete run of the program is `Invalid`. -/
theorem invalid {runs : Fin 1 → List (StepOut Loc)} (hc : P.Complete runs) {E : Type}
    {G : Exec (ids (Fin 1) Unit Unit Loc) E} (hx : P.Executes runs G) (h : G.Admitted) : G.Invalid := by
  obtain ⟨s, g, x⟩ := hc.run (Prog.not_cancels fun _ => rfl) 0
  obtain ⟨v, hv⟩ := thread g x
  have : runs = runsL v := funext fun t => by fin_cases t; exact hv
  subst this
  obtain ⟨name, hinj, hcov, hn, hro, -⟩ := hx
  exact invalid_of hn hinj hcov hro h

end LiveLoad

/-- **An atomic reads its old value at its own size.** `Returns` fixes only the bytes a read accesses, so a four-byte
read of four zero bytes may return `num (2 ^ 32)`; an `atom.cas.b32` comparing with 0 still swaps on it, since the
operation's old value is the `.b32` location's contents, its `k` bytes (S:27534–27543: `*a = operation(*a, b, c)`). -/
theorem Trunc.cas_swaps {R L : Type} [DecidableEq R] {env : Env R L} {s s' : TState R} {sem : Strength (Rd × Wr)}
    {sp : Win} {d : R} {a b c : Src R} {r : StepOut L} {told : Told} {pick : Pick}
    (h : Instr.step env s told pick (.atom sem sp 4 .cas d a [b, c]) = some (r, s')) (hb : s.num env b = 0) :
    ∃ fp xs v, r = ⟨[[.acc ⟨fp, .rmw sem (.atom .cas xs 4) (some .ret) v⟩]], []⟩ ∧
      (Upd.atom .cas xs 4 : Upd).eval (.num (2 ^ 32)) = some (.num (s.num env c % 2 ^ 32)) := by
  simp [Instr.step, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, l, -, w, hw, y, hy, -, rfl, -⟩ := h
  rw [TState.num_of_val hw] at hb
  subst hb
  exact ⟨l, _, _, rfl, by simp [Upd.eval, AtomOp.apply, TState.num_of_val hy]⟩


end Lachesis.Clean

#print axioms Lachesis.Clean.Vec.thread0
#print axioms Lachesis.Clean.Vec.thread1
#print axioms Lachesis.Clean.Vec.runs_eq
#print axioms Lachesis.Clean.Vec.no_unit
#print axioms Lachesis.Clean.Vec.ev_cases
#print axioms Lachesis.Clean.Vec.atomic_of
#print axioms Lachesis.Clean.Vec.race_free
#print axioms Lachesis.Clean.LiveLoad.thread
#print axioms Lachesis.Clean.LiveLoad.no_unit
#print axioms Lachesis.Clean.LiveLoad.ev_cases
#print axioms Lachesis.Clean.LiveLoad.invalid_of
#print axioms Lachesis.Clean.LiveLoad.invalid
#print axioms Lachesis.Clean.Trunc.cas_swaps
