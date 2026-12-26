import Proofs.Kit.Facts
import Mathlib.Tactic.FinCases

/-! # Programs decided on byte footprints

`Decided.lean` (at e56fd23c0: programs on per-byte layer) restated over the one
event type. Each program is decoded by hand as a front end would, over `Model/Syntax.lean`, and decided over every
execution (`Prog.Executes`) of every complete run of its threads (`Prog.Complete`, over `Step.lean`'s `Valid`):

* `Cmp3.mixed_race`: `tricmp3-u64-st-u32-ld-partial-overlap` (expect `bad`): a strong `st.u64` and another
  CTA's strong `ld.u32` of its low half race in every well-formed execution: they overlap without overlapping
  completely, so they are not morally strong (S:7108), and nothing orders them (S:7116–7119): PTX's mixed-size data
  race (S:7124–7129).
* `HighWord.invalid`: `mbar-high-word-stored` (reviewers, expect `bad`): every admitted execution is
  `Invalid` (S:28749–28750): the `init` is ordered before the plain `st.u32` to the object's high four bytes in coherence
  (S:7406–7407), and the write immediately before the store in coherence holds the object's state, the `init`'s or, where
  the arrive comes between, the arrive's (which reads the `init`'s state: the leftover contents are overwritten causally
  before it).
* `Atom2.no_lost_byte`: two morally strong `atom.add.u64` of one object: in no admitted execution do both read a byte
  from the initial write (per-byte atomicity, S:7429–7436).
* `AtomMixed.mixed_race`: a strong `atom.add.u32` of the low half of another CTA's strong `atom.add.u64`'s object races:
  atomicity needs moral strength, which needs complete overlap (S:7108, S:7421–7423, S:7431–7432).
* `Tear.mixed_race`: `tear-st-v2-b64-ld-v4-b32-shared` (expect `bad`): after a barrier, a strong `st.v2.b64` and
  another thread's strong `ld.v4.b32` of the same 16 bytes race in every well-formed execution: each 8-byte store
  element overlaps two 4-byte load elements without overlapping either completely (S:7097–7108, S:7124–7129).

An execution of the runs is any execution naming each of its events by a position of the runs or a
location (`Prog.Executes`), so each program's events are listed by what they are (`ev_cases`, read off their names by
`Prog.name_cases`), and the events a claim names are the ones at those positions (`Prog.ev_own`). claims over its
one execution of the runs, `P.exec runs rf co`, are stated here over every execution of them; a claim a check made of the
parts named `.part t i j` is made of every event the thread's record `i` holds at that place. helper lemmas over
`P.exec` (`reads_only`, `plain`, `facts`, `writers`, `readers`, `perf_own`, `From`, ...) are restated as the facts these
proofs read off `ev_cases` (`no_alloc` has none: the job head's `Race` has no allocator conjunct); the general section's `Plain` and `base_closed` are `cause_closed` here, whose
premises are the three `Plain` kept (no release, no unit, no `mbarrier.init`; `noaccess` follows from no unit).

That some admitted execution exists (the `bad` direction's run) is shown apart (`Witness.lean`). -/

namespace Lachesis.Decided

open Lachesis Lachesis.Exec

set_option linter.unusedSectionVars false

/-! ## Causality without a release, a unit or an `init`

In an execution with no unit and no `mbarrier.init`, causality from a set of events closed under program order, none of
which releases, stays in the set, or begins with an observation. -/

section General

variable {I : Ids} [I.One] {E : Type} {G : Exec I E}

/-- An observation begins with a step from a write to a reader of one of its bytes atomic with it: morally strong, or
a step of one object's word (`Exec.Obs`'s second way). -/
theorem obs_first {x z : E} (h : G.Obs x z) : ∃ r l, G.rf x l r ∧ G.AtomicWith x r := by
  rcases h with h | ⟨h, -⟩
  · induction h with
    | single h => exact ⟨_, h.1.1.choose, h.1.1.choose_spec, .inl h.2⟩
    | tail _ _ ih => exact ih
  · induction h with
    | single h => exact ⟨_, h.1.1.choose, h.1.1.choose_spec, h.2⟩
    | tail _ _ ih => exact ih

/-- An observation from a write that is no object's step begins with a hop to a morally strong reader. -/
theorem obs_first_ms {x z : E} (h : G.Obs x z) (hx : G.obj x = false) : ∃ r l, G.rf x l r ∧ G.MorallyStrong x r := by
  obtain ⟨r, l, hrf, hm | ⟨ho, -⟩⟩ := obs_first h
  · exact ⟨r, l, hrf, hm⟩
  · rw [hx] at ho; cases ho

/-- **Causality from a closed set.** Base causality never leaves a set of events closed under program order none of
which releases, where no event is a unit's (no pipelined pair, no completion, no issue), none is an after-fence, an
`mbarrier.init` (no D-INIT signal) or a grant (`Joins`), and the Fence-SC order
relates only `fence.sc`s (`WF.sc_wf`), which release; causality from it stays in it, or begins with an observation. -/
theorem cause_closed (S : E → Prop) (hpo : ∀ a b, S a → G.po a b → S b) (hrel : ∀ x, S x → G.rel x = false)
    (hu : ∀ e i b, G.ev e ≠ .unit i b) (hf : ∀ e, ¬G.IsMbarInit e) (ha : ∀ e, G.tcAfterFence e = false)
    (hj : ∀ e s, ¬G.Joins e s) (hsc : ∀ a b, G.sc a b → G.ScFence a ∧ G.ScFence b)
    {x y : E} (hx : S x) (h : G.Cause x y) : S y ∨ ∃ z, G.Obs x z := by
  have hsync : ∀ {x y}, S x → ¬G.Sync x y := by
    rintro x y hx ⟨h | ⟨w, r, hw, -⟩, -⟩
    · obtain ⟨t, r, k, s, he⟩ := (hsc _ _ h).1; have := hrel _ hx; simp [Exec.rel, he, Exec.acc?] at this
    · have := hw.1; rw [hrel _ hx] at this; cases this
  have reach : ∀ {x y}, S x → G.BaseCause x y → S y := fun {x y} hx h => by
    obtain ⟨s, hs, h⟩ := h
    induction h with
    | refl =>
      rcases hs with _ | hs
      exacts [hx, hpo _ _ hx (Racer.aloneBefore_po hu hj hs)]
    | tail _ e ih => exact (Racer.carries_cases hu ha e).elim (hpo _ _ ih) fun h => (hsync ih h).elim
  simp only [Exec.Cause, Exec.not_visible, false_or] at h
  rcases h with h | ⟨z, ho, -⟩ | ⟨hfr, -⟩
  · exact .inl (reach hx h.reach)
  · exact .inr ⟨z, ho⟩
  · exact (hf _ hfr).elim

/-- A thread's events are closed under program order. -/
theorem po_thread {t : I.Th} {a b : E} (ha : ∃ r k x, G.ev a = .own t r k x) (h : G.po a b) :
    ∃ r k x, G.ev b = .own t r k x := by
  obtain ⟨r, k, x, ha⟩ := ha
  obtain ⟨t', r1, r2, k1, k2, x1, y, ha', hb, -⟩ := h
  rw [ha] at ha'; cases ha'
  exact ⟨_, _, _, hb⟩

end General

/-- Two footprints of one access are one: an address reaches its bytes once. -/
theorem bytes_of {R L : Type} [DecidableEq R] {env : Env R L} {sp : Win} {al k n : Nat} {l l' : List L}
    (h : env.bytes sp al k n = some l) (h' : env.bytes sp al k n = some l') : l = l' :=
  Option.some.inj (h.symm.trans h')

/-- An `atom` line's step. -/
theorem valid_atom {R L : Type} [DecidableEq R] {env : Env R L} {s s' : TState R} {r : StepOut L} {sem : Strength (Rd × Wr)}
    {sp : Win} {k : Nat} {o : AtomOp} {d : R} {a : Src R} {srcs : List (Src R)}
    (hc : env.code[s.pc]? = some (none, .atom sem sp k o d a srcs)) (h : Valid env s r s') :
    ∃ l u n, r = ⟨[[.acc ⟨l, .rmw sem (.atom o (srcs.map (s.num env · % 2 ^ (8 * k))) k) (some .ret) u⟩]], []⟩ ∧
      env.bytes sp k k (s.num env a) = some l ∧ srcs.length = o.arity ∧
      Loaded k u n ∧ s' = (s.set d n).adv := by
  obtain ⟨told, pick, h⟩ := valid_line hc h
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, l, hl, ys, hys, _, hx, h⟩ := h
  have hn := (Option.guard_eq_some' _).mp hx
  obtain rfl := TState.map_num_of_mapM hys
  rw [← TState.num_of_val hv] at hl
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨l, _, _, by simp [Function.comp_def], hl, by simpa using hn, Val.loads .., rfl⟩

/-! ## mixed-size race

`grid 2`; `.global .align 8 .u64 x`; thread 0 of CTA 0: `mov.u64 %rd1, 1; st.relaxed.gpu.global.u64 [x], %rd1`;
thread 0 of CTA 1: `ld.relaxed.gpu.global.u32 %r1, [x]`. Expect `bad`. -/

namespace Cmp3

/-- The eight bytes of `x`. -/
inductive Loc
  | x (i : Fin 8)
  deriving DecidableEq

instance : Inhabited Loc := ⟨.x 0⟩

/-- `x` at global address 0: the byte address `n` names, where `n` is aligned to `al`. -/
def locate (_ : Win) (al n : Nat) : Option Loc := if h : n % al = 0 ∧ n < 8 then some (.x ⟨n, h.2⟩) else none

/-- `%rd1`, `%r1`. -/
abbrev Reg := Fin 2

def code (t : Fin 2) : List (Instr Reg) :=
  if t = 0 then [.alu .mov 0 [.imm 1], .st (.strong .relaxed .gpu) (.sp .global) 8 (.imm 0) [.reg 0], .exit]
  else [.ld (.strong .relaxed .gpu) (.sp .global) 4 [1] (.imm 0), .exit]

def env (t : Fin 2) : Env Reg Loc :=
  { code := (code t).map (none, ·), tid := 0, locate, round := fun _ => default, wgLanes := 1, ctaSize := 1, cluSize := 1, leader := fun _ => 0, policy := cachePolicies.contains,
    bar := fun _ => default, meet := fun _ _ => default }

def P : Prog (Fin 2) (Fin 2) Unit Loc Reg :=
  { env, cta := id, clu := fun _ => (), init := fun _ => .num 0, space := fun _ => .global, home := fun _ => 0,
    answer := fun _ => none }

def x8 : List Loc := (List.finRange 8).map .x
def x4 : List Loc := [.x 0, .x 1, .x 2, .x 3]

def recs0 : List (StepOut Loc) :=
  [⟨[], []⟩, ⟨[[.acc ⟨x8, .write (.strong .relaxed .gpu) 1⟩]], []⟩, ⟨[[.exit]], []⟩]

def recs1 (v : Val) : List (StepOut Loc) :=
  [⟨[[.acc ⟨x4, .read (.strong .relaxed .gpu) .ret v⟩]], []⟩, ⟨[[.exit]], []⟩]

theorem bytes8 (t : Fin 2) : (env t).bytes (.sp .global) 8 8 0 = some x8 := by fin_cases t <;> decide
theorem bytes4 (t : Fin 2) : (env t).bytes (.sp .global) 4 4 0 = some x4 := by fin_cases t <;> decide

theorem thread0 {rs : List (StepOut Loc)} {s : TState Reg} (g0 : Run (env 0) (env 0).start rs s)
    (hx : Exited (env 0) s) : rs = recs0 := by
  obtain ⟨r, rs, hrs, s1, h1, g1⟩ := run_cons g0 hx (by rfl); subst hrs; clear g0
  obtain ⟨rfl, -, rfl⟩ := valid_alu (by rfl) h1
  obtain ⟨r, rs, hrs, s1, h1, g2⟩ := run_cons g1 hx (by rfl); subst hrs; clear g1
  obtain ⟨l, rfl, hl, rfl⟩ := valid_st (by rfl) h1
  obtain rfl := bytes_of hl (bytes8 0)
  obtain ⟨r, rs, hrs, s1, h1, g3⟩ := run_cons g2 hx (by rfl); subst hrs; clear g2
  obtain ⟨rfl, rfl⟩ := valid_exit (by rfl) h1
  obtain ⟨rfl, -⟩ := run_exited g3 (by rfl)
  simp [recs0, TState.num, TState.val, TState.set, TState.adv, AluOp.apply]

theorem thread1 {rs : List (StepOut Loc)} {s : TState Reg} (g0 : Run (env 1) (env 1).start rs s)
    (hx : Exited (env 1) s) : ∃ v, rs = recs1 v := by
  obtain ⟨r, rs, hrs, s1, h1, g1⟩ := run_cons g0 hx (by rfl); subst hrs; clear g0
  obtain ⟨l, v, n, rfl, hl, -, rfl⟩ := valid_ld (by rfl) h1
  obtain rfl := bytes_of hl (bytes4 1)
  obtain ⟨r, rs, hrs, s1, h1, g2⟩ := run_cons g1 hx (by rfl); subst hrs; clear g1
  obtain ⟨rfl, rfl⟩ := valid_exit (by rfl) h1
  obtain ⟨rfl, -⟩ := run_exited g2 (by rfl)
  exact ⟨v, rfl⟩

def runsV (v : Val) : Fin 2 → List (StepOut Loc) := fun t => if t = 0 then recs0 else recs1 v

/-- Every complete run's records. -/
theorem runs_eq {runs : Fin 2 → List (StepOut Loc)} (hc : P.Complete runs) : ∃ v, runs = runsV v := by
  obtain ⟨s0, g0, x0⟩ := hc.run (Prog.not_cancels fun _ => rfl) 0
  obtain ⟨s1, g1, x1⟩ := hc.run (Prog.not_cancels fun _ => rfl) 1
  obtain ⟨v, hv⟩ := thread1 g1 x1
  refine ⟨v, funext fun t => ?_⟩
  fin_cases t
  · exact thread0 g0 x0
  · exact hv

/-- No record starts a unit. -/
theorem no_unit (v : Val) (t : Fin 2) (i : Nat) (r : StepOut Loc) (h : (runsV v t)[i]? = some r) : r.unit = [] := by
  have : ∀ r ∈ runsV v t, r.unit = [] := by fin_cases t <;> simp [runsV, recs0, recs1]
  exact this r (List.mem_of_getElem? h)

section
variable {v : Val} {E : Type} {G : Exec (ids (Fin 2) (Fin 2) Unit Loc) E} {name : E → Name (Fin 2) Loc}
  (hn : ∀ e, P.evAt (runsV v) (name e) = some ((G.ev e).mapE name))
include hn

/-- The store and the load. -/
abbrev evSt : Event (ids (Fin 2) (Fin 2) Unit Loc) E := .own 0 (0, 1) 0 (.acc ⟨x8, .write (.strong .relaxed .gpu) 1⟩)
abbrev evLd (v : Val) : Event (ids (Fin 2) (Fin 2) Unit Loc) E := .own 1 (1, 0) 0 (.acc ⟨x4, .read (.strong .relaxed .gpu) .ret v⟩)

/-- What each event is: an initial value, the store, the load, or an exit. -/
theorem ev_cases (e : E) : (∃ l, G.ev e = .init l (.num 0)) ∨ G.ev e = evSt ∨ G.ev e = .own 0 (0, 2) 0 .exit ∨
    G.ev e = evLd v ∨ G.ev e = .own 1 (1, 1) 0 .exit := by
  rcases Prog.name_cases hn (no_unit v) e with ⟨l, -, he⟩ | ⟨t, i, k, j, y, -, hy, he⟩
  · exact .inl ⟨l, he⟩
  · unfold ownAt at hy
    fin_cases t <;> rcases i with _ | _ | _ | i <;> rcases k with _ | _ | k <;> rcases j with _ | j <;>
      simp [runsV, recs0, recs1] at hy <;> subst hy <;> simp [he]

theorem facts : (∀ e i b, G.ev e ≠ .unit i b) ∧ (∀ e, ¬G.IsMbarInit e) ∧ (∀ e, G.rel e = false) ∧
    (∀ e, G.tcAfterFence e = false) ∧ ∀ e s, ¬G.Joins e s := by
  refine ⟨fun e i b he' => ?_, fun e ⟨t, r, k, fp, c, he'⟩ => ?_, fun e => ?_, fun e => ?_, fun e s ⟨hg, _⟩ => ?_⟩ <;>
    rcases ev_cases hn e with ⟨l, he⟩ | he | he | he | he <;> simp_all [Exec.rel, Op.rel, Exec.acc?, Exec.upd?, Exec.tcAfterFence]

/-- The store and any event that is the load are not of one footprint (byte 4), so not morally strong (S:7108). -/
theorem not_strong {a b : E} (ha : G.ev a = evSt) (hb : G.ev b = evLd v) : ¬G.MorallyStrong a b := fun hm => by
  have hs := hm.2.2 (.inr (by simp [Exec.Writes, Exec.acc?, ha, Op.writes]))
    (.inl (by simp [Exec.Reads, Exec.acc?, hb, Op.reads]))
  have := (hs.1 (.x 4)).1 (by simp [Exec.In, Exec.fp, Ev.fp, ha, x8, List.finRange])
  simp [Exec.In, Exec.fp, Ev.fp, hb, x4] at this

/-- **The race**: in every well-formed execution of the runs, the store and the load race at byte `x 0`. -/
theorem race (hcov : ∀ n, (P.evAt (runsV v) n).isSome → ∃ e, name e = n) (h : G.WF) : G.Race := by
  obtain ⟨hu, hf, hrel, haf, hj⟩ := facts hn
  obtain ⟨a, ha⟩ := hcov (.own 0 1 0 0) rfl
  obtain ⟨b, hb⟩ := hcov (.own 1 0 0 0) rfl
  have ea : G.ev a = evSt := Prog.ev_own hn ha rfl
  have eb : G.ev b = evLd v := Prog.ev_own hn hb rfl
  have hab : ¬G.Cause a b := fun hc => by
    rcases cause_closed (fun e => ∃ r k x, G.ev e = .own 0 r k x) (fun _ _ ha h => po_thread ha h)
      (fun x _ => hrel x) hu hf haf hj h.sc_wf ⟨_, _, _, ea⟩ hc with ⟨r, k, x, he⟩ | ⟨z, ho⟩
    · rw [eb] at he; simp at he
    · obtain ⟨r, l, hrf, hm⟩ := obs_first_ms ho (by simp [Exec.obj, ea, Op.obj, Exec.acc?])
      have hr := (h.rf_wf a l r hrf).2.1
      rcases ev_cases hn r with ⟨l', he⟩ | he | he | he | he
      · simp [Exec.Reads, Exec.acc?, he] at hr
      · simp [Exec.Reads, Exec.acc?, he, Op.reads] at hr
      · simp [Exec.Reads, Exec.acc?, he] at hr
      · exact not_strong hn ea he hm
      · simp [Exec.Reads, Exec.acc?, he] at hr
  have hba : ¬G.Cause b a := fun hc => by
    rcases cause_closed (fun e => ∃ r k x, G.ev e = .own 1 r k x) (fun _ _ ha h => po_thread ha h)
      (fun x _ => hrel x) hu hf haf hj h.sc_wf ⟨_, _, _, eb⟩ hc with ⟨r, k, x, he⟩ | ⟨z, ho⟩
    · rw [ea] at he; simp at he
    · obtain ⟨r, l, hrf, -⟩ := obs_first ho
      have hw := (h.rf_wf b l r hrf).1
      simp [Exec.Writes, Exec.acc?, eb, Op.writes] at hw
  refine ⟨.x 0, a, b, by simp [Exec.Writes, Exec.acc?, ea, Op.writes],
    .inl (by simp [Exec.Reads, Exec.acc?, eb, Op.reads]), not_init_own ea, not_init_own eb,
    by simp [Exec.In, Exec.fp, Ev.fp, ea, x8, List.finRange], by simp [Exec.In, Exec.fp, Ev.fp, eb, x4],
    ?_, ?_, hab, hba, Exec.not_sameWrite_of_reads (.inr (by simp [Exec.Reads, Exec.acc?, eb, Op.reads]))⟩
  · rintro ⟨i, hi, -⟩; rw [unitOf_none hu] at hi; cases hi
  · rintro (hm | ⟨ho, -⟩)
    · exact not_strong hn ea eb hm
    · simp [Exec.obj, ea, Op.obj, Exec.acc?] at ho

end

/-- **program is racy**: every well-formed execution of every complete run has a data race (here PTX's
mixed-size data race, S:7124–7129). -/
theorem mixed_race {runs : Fin 2 → List (StepOut Loc)} (hc : P.Complete runs) {E : Type}
    {G : Exec (ids (Fin 2) (Fin 2) Unit Loc) E} (hx : P.Executes runs G) (h : G.WF) : G.Race := by
  obtain ⟨v, rfl⟩ := runs_eq hc
  obtain ⟨name, -, hcov, hn, -⟩ := hx
  exact race hn hcov h

end Cmp3

/-! ## `mbar-high-word-stored`

`block 1`; `.shared .b64 bar`; `mbarrier.init.shared::cta.b64 [bar], 1; st.shared.u32 [bar+4], 0;
mbarrier.arrive.release.cta.shared::cta.b64 %rd0, [bar]`. Expect `bad` (S:28749–28750). `bar` is the shared window's
offset 0 (`Src.shared`). -/

namespace HighWord

inductive Loc
  | bar (i : Fin 8)
  deriving DecidableEq

instance : Inhabited Loc := ⟨.bar 0⟩

def locate (_ : Win) (al n : Nat) : Option Loc := if h : n % al = 0 ∧ n < 8 then some (.bar ⟨n, h.2⟩) else none

abbrev Reg := Fin 1

def code : List (Instr Reg) :=
  [.mbInit (.shared 0) (.imm 1), .st .weak (.sp .shared) 4 (.shared 4) [.imm 0],
   .arrive (.strong (.relaxed, .release) .cta) (.sp .shared) 0 (.shared 0) (.imm 1) (.imm 0), .exit]

def env (_ : Fin 1) : Env Reg Loc :=
  { code := code.map (none, ·), tid := 0, locate, round := fun _ => default, wgLanes := 1, ctaSize := 1, cluSize := 1, leader := fun _ => 0, policy := cachePolicies.contains,
    bar := fun _ => default, meet := fun _ _ => default }

def P : Prog (Fin 1) Unit Unit Loc Reg :=
  { env, cta := fun _ => (), clu := fun _ => (), init := fun _ => .leftover, space := fun _ => .shared,
    home := fun _ => (), answer := fun _ => none }

def b8 : List Loc := (List.finRange 8).map .bar
def hi4 : List Loc := [.bar 4, .bar 5, .bar 6, .bar 7]

/-- The `init`'s count. -/
def one : MbCount := ⟨1, by decide⟩

def recs (v : Val) : List (StepOut Loc) :=
  [⟨[[.acc ⟨b8, .fresh one⟩]], []⟩, ⟨[[.acc ⟨hi4, .write .weak 0⟩]], []⟩,
   ⟨[[.acc ⟨b8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) v⟩]], []⟩, ⟨[[.exit]], []⟩]

theorem bytes8 : (env 0).bytes (.sp .shared) 8 8 0 = some b8 := by decide
theorem bytes4 : (env 0).bytes (.sp .shared) 4 4 4 = some hi4 := by decide

theorem mem_b8 (l : Loc) : l ∈ b8 := by cases l; simp [b8]

theorem thread {rs : List (StepOut Loc)} {s : TState Reg} (g0 : Run (env 0) (env 0).start rs s) (hx : Exited (env 0) s) :
    ∃ v, rs = recs v := by
  obtain ⟨r, rs, hrs, s1, h1, g1⟩ := run_cons g0 hx (by rfl); subst hrs; clear g0
  obtain ⟨l, c, rfl, hl, hcnt, rfl⟩ := valid_mbInit (by rfl) h1
  obtain rfl := bytes_of hl bytes8
  obtain rfl : c = one := Option.some.inj (hcnt.symm.trans rfl)
  obtain ⟨r, rs, hrs, s1, h1, g2⟩ := run_cons g1 hx (by rfl); subst hrs; clear g1
  obtain ⟨l, rfl, hl, rfl⟩ := valid_st (by rfl) h1
  obtain rfl := bytes_of hl bytes4
  obtain ⟨r, rs, hrs, s1, h1, g3⟩ := run_cons g2 hx (by rfl); subst hrs; clear g2
  obtain ⟨l, c, v, n, rfl, hl, hc, rfl⟩ := valid_arrive (by rfl) h1
  obtain rfl : c = one := Option.some.inj (hc.symm.trans rfl)
  obtain rfl := bytes_of hl bytes8
  obtain ⟨r, rs, hrs, s1, h1, g4⟩ := run_cons g3 hx (by rfl); subst hrs; clear g3
  obtain ⟨rfl, rfl⟩ := valid_exit (by rfl) h1
  obtain ⟨rfl, -⟩ := run_exited g4 (by rfl)
  exact ⟨v, by simp [recs, TState.num, TState.val, one]⟩

def runsH (v : Val) : Fin 1 → List (StepOut Loc) := fun _ => recs v

theorem no_unit (v : Val) (t : Fin 1) (i : Nat) (r : StepOut Loc) (h : (runsH v t)[i]? = some r) : r.unit = [] := by
  have : ∀ r ∈ runsH v t, r.unit = [] := by simp [runsH, recs]
  exact this r (List.mem_of_getElem? h)

/-- An arrive on an object's state leaves an object's state. -/
theorem arrive_obj {u : Val} (h : u.obj = true) : (((Upd.mb 1 0 : Upd).eval u).getD u).obj = true := by
  cases u with
  | mbar s => simp only [Upd.eval, Upd.mbStep]; split <;> rfl
  | _ => simp_all [Val.obj, Upd.eval, Upd.mbStep]

section
variable {v : Val} {E : Type} {G : Exec (ids (Fin 1) Unit Unit Loc) E} {name : E → Name (Fin 1) Loc}
  (hn : ∀ e, P.evAt (runsH v) (name e) = some ((G.ev e).mapE name))
include hn

/-- The `init`, the store over the high word, the arrive. -/
abbrev evIni : Event (ids (Fin 1) Unit Unit Loc) E := .own 0 (0, 0) 0 (.acc ⟨b8, .fresh one⟩)
abbrev evSt : Event (ids (Fin 1) Unit Unit Loc) E := .own 0 (0, 1) 0 (.acc ⟨hi4, .write .weak 0⟩)
abbrev evArr (v : Val) : Event (ids (Fin 1) Unit Unit Loc) E :=
  .own 0 (0, 2) 0 (.acc ⟨b8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) v⟩)

/-- What each event is, by its name: an initial value, the `init`, the store, the arrive, the exit. -/
theorem ev_cases (e : E) : (∃ l, G.ev e = .init l .leftover) ∨ (name e = .own 0 0 0 0 ∧ G.ev e = evIni) ∨
    (name e = .own 0 1 0 0 ∧ G.ev e = evSt) ∨ (name e = .own 0 2 0 0 ∧ G.ev e = evArr v) ∨
    G.ev e = .own 0 (0, 3) 0 .exit := by
  rcases Prog.name_cases hn (no_unit v) e with ⟨l, -, he⟩ | ⟨t, i, k, j, y, hne, hy, he⟩
  · exact .inl ⟨l, he⟩
  · unfold ownAt at hy
    fin_cases t
    rcases i with _ | _ | _ | _ | i <;> rcases k with _ | _ | k <;> rcases j with _ | j <;>
      simp [runsH, recs] at hy <;> subst hy <;> simp [he, hne]

/-- **The store over the object's high word is undefined**: in every admitted execution the `init` precedes the plain
store in coherence (the two overlap at bytes 4–7, S:7406–7407), and the write immediately before the store in coherence
holds the object's state: the `init`, or the arrive where it comes between, which reads the `init`'s state (`Invalid`,
S:28749–28750). -/
theorem invalid_of (hinj : Function.Injective name) (hcov : ∀ n, (P.evAt (runsH v) n).isSome → ∃ e, name e = n)
    (hro : G.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2) (h : G.Admitted) : G.Invalid := by
  obtain ⟨ini, hini⟩ := hcov (.own 0 0 0 0) rfl
  obtain ⟨st, hst⟩ := hcov (.own 0 1 0 0) rfl
  obtain ⟨arr, harr⟩ := hcov (.own 0 2 0 0) rfl
  have eini : G.ev ini = evIni := Prog.ev_own hn hini rfl
  have est : G.ev st = evSt := Prog.ev_own hn hst rfl
  have earr : G.ev arr = evArr v := Prog.ev_own hn harr rfl
  have wini : G.Writes ini := by simp [Exec.Writes, Exec.acc?, eini, Op.writes]
  have wst : G.Writes st := by simp [Exec.Writes, Exec.acc?, est, Op.writes]
  have warr : G.Writes arr := by simp [Exec.Writes, Exec.acc?, earr, Op.writes]
  have rarr : G.Reads arr := by simp [Exec.Reads, Exec.acc?, earr, Op.reads]
  have nrst : ¬G.Reads st := by simp [Exec.Reads, Exec.acc?, est, Op.reads]
  have inIni : ∀ l, G.In ini l := fun l => by simp [Exec.In, Exec.fp, Ev.fp, eini, mem_b8]
  have inArr : ∀ l, G.In arr l := fun l => by simp [Exec.In, Exec.fp, Ev.fp, earr, mem_b8]
  have st4 : G.In st (.bar 4) := by simp [Exec.In, Exec.fp, Ev.fp, est, hi4]
  have cause : ∀ y, (G.ev y = evSt ∨ G.ev y = evArr v) → G.Cause ini y := fun y hy => by
    rcases hy with hy | hy <;>
      exact h.base_cause (CausalPo.base (.of (Prog.po_own hro eini hy (.inl (by decide)))
        (by simp [Exec.tcgen05, Exec.tcAfterFence, eini, hy]))) (proxy_own eini) (proxy_own hy)
  have co_st : G.co ini st := h.co_of_cause wini wst ⟨_, inIni _, st4⟩ (ne_of_ev eini est (by simp)) (cause st (.inl est))
  have co_arr : G.co ini arr := h.co_of_cause wini warr ⟨_, inIni (.bar 0), inArr _⟩ (ne_of_ev eini earr (by simp))
    (cause arr (.inr earr))
  rcases h.wf.co_total arr st warr wst ⟨_, inArr _, st4⟩ (ne_of_ev earr est (by simp)) with c | c
  · -- the arrive is immediately before the store, and holds the state it read from the `init`
    refine .inr (.inl ⟨arr, st, c, fun x hx hxs => ?_, ?_, nrst⟩)
    · obtain ⟨hwx, -, l, hxl, -⟩ := h.wf.co_wf x st hxs
      rcases ev_cases hn x with ⟨l', he⟩ | ⟨hnx, -⟩ | ⟨hnx, -⟩ | ⟨hnx, -⟩ | he
      · exact h.co_cycle hx (h.wf.co_init x arr ⟨_, _, he⟩ warr ⟨l, hxl, inArr l⟩ (ne_of_ev he earr (by simp)))
      · obtain rfl := hinj (hnx.trans hini.symm); exact h.co_cycle hx co_arr
      · obtain rfl := hinj (hnx.trans hst.symm); exact h.wf.co_irrefl _ hxs
      · obtain rfl := hinj (hnx.trans harr.symm); exact h.wf.co_irrefl _ hx
      · simp [Exec.Writes, Exec.acc?, he] at hwx
    · obtain ⟨w0, hw0⟩ := h.wf.rf_total arr (.bar 0) rarr (inArr _)
      obtain ⟨hww0, -, hw0l, -⟩ := h.wf.rf_wf w0 _ arr hw0
      have hobj : (G.wv w0).obj = true := by
        rcases ev_cases hn w0 with ⟨l', he⟩ | ⟨-, he⟩ | ⟨-, he⟩ | ⟨hnx, -⟩ | he
        · exact (h.no_read_init hw0 ⟨_, _, he⟩ wini (inIni _) (not_init_own eini)
            (ne_of_ev eini earr (by simp)) (cause arr (.inr earr))).elim
        · simp [Exec.wv, he, Val.obj, Exec.acc?]
        · simp [Exec.In, Exec.fp, Ev.fp, he, hi4] at hw0l
        · obtain rfl := hinj (hnx.trans harr.symm); exact (h.rf_self hw0 (not_init_own earr)).elim
        · simp [Exec.Writes, Exec.acc?, he] at hww0
      have ho := (h.wf.rv_wf arr rarr).obj_of hw0 hobj
      have hrv : G.rv arr = v := by simp [Exec.rv, earr, Op.rv?, Exec.acc?]
      have hwv : G.wv arr = ((Upd.mb 1 0 : Upd).eval v).getD v := by simp [Exec.wv, earr, Exec.acc?]
      rw [hwv]
      exact arrive_obj (by rwa [← hrv])
  · -- the `init` is immediately before the store
    refine .inr (.inl ⟨ini, st, co_st, fun x hx hxs => ?_, by simp [Exec.wv, eini, Val.obj, Exec.acc?], nrst⟩)
    obtain ⟨hwx, -, l, hxl, -⟩ := h.wf.co_wf x st hxs
    rcases ev_cases hn x with ⟨l', he⟩ | ⟨hnx, -⟩ | ⟨hnx, -⟩ | ⟨hnx, -⟩ | he
    · exact h.co_cycle hx (h.wf.co_init x ini ⟨_, _, he⟩ wini ⟨l, hxl, inIni l⟩ (ne_of_ev he eini (by simp)))
    · obtain rfl := hinj (hnx.trans hini.symm); exact h.wf.co_irrefl _ hx
    · obtain rfl := hinj (hnx.trans hst.symm); exact h.wf.co_irrefl _ hxs
    · obtain rfl := hinj (hnx.trans harr.symm); exact h.co_cycle hxs c
    · simp [Exec.Writes, Exec.acc?, he] at hwx

end

/-- Every admitted execution of every complete run of the program is `Invalid`. -/
theorem invalid {runs : Fin 1 → List (StepOut Loc)} (hc : P.Complete runs) {E : Type}
    {G : Exec (ids (Fin 1) Unit Unit Loc) E} (hx : P.Executes runs G) (h : G.Admitted) : G.Invalid := by
  obtain ⟨s, g, x⟩ := hc.run (Prog.not_cancels fun _ => rfl) 0
  obtain ⟨v, hv⟩ := thread g x
  have : runs = runsH v := funext fun t => by fin_cases t; exact hv
  subst this
  obtain ⟨name, hinj, hcov, hn, hro, -⟩ := hx
  exact invalid_of hn hinj hcov hro h

end HighWord

/-! ## Two atomics on one object

`Atom2`: `block 2`; `.shared .align 8 .u64 x`; thread 0: `atom.relaxed.cta.shared.add.u64 %rd1, [x], 1`; thread 1:
`atom.relaxed.cta.shared.add.u64 %rd1, [x], 4294967296` (`x` the shared window's offset 0, `Src.shared`). Morally strong
(one CTA, `.cta` scope, the same eight bytes): no update is lost at any byte (S:7429–7436).

`AtomMixed`: `grid 2`; `.global .align 8 .u64 x`; thread 0 of CTA 0: `atom.relaxed.gpu.global.add.u64 %rd1, [x], 1`;
thread 0 of CTA 1: `atom.relaxed.gpu.global.add.u32 %r1, [x], 1`. Not morally strong (S:7108): a mixed-size data race
(S:7124–7129). -/

/-- The eight bytes of `x`. -/
inductive XLoc
  | x (i : Fin 8)
  deriving DecidableEq

instance : Inhabited XLoc := ⟨.x 0⟩

def xlocate (_ : Win) (al n : Nat) : Option XLoc := if h : n % al = 0 ∧ n < 8 then some (.x ⟨n, h.2⟩) else none

def x8 : List XLoc := (List.finRange 8).map .x

theorem mem_x8 (l : XLoc) : l ∈ x8 := by cases l; simp [x8]

/-- An atomic's records: its update `u` of `k` bytes of footprint `fp` at scope `sc`, and the value `v` it read. -/
def atomRecs (o : AtomOp) (xs : List Nat) (k : Nat) (fp : List XLoc) (sc : Scope) (v : Val) : List (StepOut XLoc) :=
  [⟨[[.acc ⟨fp, .rmw (.strong (.relaxed, .relaxed) sc) (.atom o xs k) (some .ret) v⟩]], []⟩, ⟨[[.exit]], []⟩]

/-- An atomic thread: `atom.relaxed.sc.sp.add.uk %d, [a], b`. -/
def atomEnv (sp : Space) (sc : Scope) (k b : Nat) (a : Src (Fin 1)) : Env (Fin 1) XLoc :=
  { code := [(none, .atom (.strong (.relaxed, .relaxed) sc) (.sp sp) k (.alu (.add (8 * k))) 0 a [.imm b]), (none, .exit)], tid := 0,
    locate := xlocate, round := fun _ => default, wgLanes := 1, ctaSize := 1, cluSize := 1, leader := fun _ => 0, policy := cachePolicies.contains, bar := fun _ => default,
    meet := fun _ _ => default }

/-- An atomic thread's every complete run. -/
theorem atom_thread {sp : Space} {sc : Scope} {k b : Nat} {a : Src (Fin 1)} {rs : List (StepOut XLoc)} {s : TState (Fin 1)}
    (g0 : Run (atomEnv sp sc k b a) (atomEnv sp sc k b a).start rs s) (hx : Exited (atomEnv sp sc k b a) s) :
    ∃ (u : AtomOp × List Nat) (v : Val) (l : _), rs = atomRecs u.1 u.2 k l sc v ∧
      (atomEnv sp sc k b a).bytes (.sp sp) k k ((atomEnv sp sc k b a).start.num (atomEnv sp sc k b a) a) = some l := by
  obtain ⟨r, rs, hrs, s1, h1, g1⟩ := run_cons g0 hx (by rfl); subst hrs; clear g0
  obtain ⟨l, u, n, rfl, hl, -, -, rfl⟩ := valid_atom (by rfl) h1
  obtain ⟨r, rs, hrs, s1, h1, g2⟩ := run_cons g1 hx (by rfl); subst hrs; clear g1
  obtain ⟨rfl, rfl⟩ := valid_exit (by rfl) h1
  obtain ⟨rfl, -⟩ := run_exited g2 (by rfl)
  exact ⟨(_, _), u, l, rfl, hl⟩

namespace Atom2

def P : Prog (Fin 2) Unit Unit XLoc (Fin 1) :=
  { env := fun t => atomEnv .shared .cta 8 (if t = 0 then 1 else 4294967296) (.shared 0), cta := fun _ => (),
    clu := fun _ => (), init := fun _ => .num 0, space := fun _ => .shared, home := fun _ => (),
    answer := fun _ => none }

def runsF (f g : AtomOp × List Nat) (u w : Val) : Fin 2 → List (StepOut XLoc) :=
  fun t => if t = 0 then atomRecs f.1 f.2 8 x8 .cta u else atomRecs g.1 g.2 8 x8 .cta w

theorem runs_eq {runs : Fin 2 → List (StepOut XLoc)} (hc : P.Complete runs) : ∃ f g u w, runs = runsF f g u w := by
  obtain ⟨s0, g0, e0⟩ := hc.run (Prog.not_cancels fun _ => rfl) 0
  obtain ⟨s1, g1, e1⟩ := hc.run (Prog.not_cancels fun _ => rfl) 1
  obtain ⟨f, u, l, hf, hl⟩ := atom_thread g0 e0
  obtain ⟨g, w, l', hg, hl'⟩ := atom_thread g1 e1
  obtain rfl := bytes_of hl (show (P.env 0).bytes (.sp .shared) 8 8 0 = some x8 by decide)
  obtain rfl := bytes_of hl' (show (P.env 1).bytes (.sp .shared) 8 8 0 = some x8 by decide)
  refine ⟨f, g, u, w, funext fun t => ?_⟩
  fin_cases t
  · exact hf
  · exact hg

theorem no_unit (f g : AtomOp × List Nat) (u w : Val) (t : Fin 2) (i : Nat) (r : StepOut XLoc)
    (h : (runsF f g u w t)[i]? = some r) : r.unit = [] := by
  have : ∀ r ∈ runsF f g u w t, r.unit = [] := by fin_cases t <;> simp [runsF, atomRecs]
  exact this r (List.mem_of_getElem? h)

section
variable {f g : AtomOp × List Nat} {u w : Val} {E : Type} {G : Exec (ids (Fin 2) Unit Unit XLoc) E}
  {name : E → Name (Fin 2) XLoc} (hn : ∀ e, P.evAt (runsF f g u w) (name e) = some ((G.ev e).mapE name))
include hn

/-- What each event is, by its name: an initial value, an atomic, an exit. -/
theorem ev_cases (e : E) : (∃ l, G.ev e = .init l (.num 0)) ∨
    (name e = .own 0 0 0 0 ∧ G.ev e = .own 0 (0, 0) 0 (.acc ⟨x8, .rmw (.strong (.relaxed, .relaxed) .cta) (.atom f.1 f.2 8) (some .ret) u⟩)) ∨
    G.ev e = .own 0 (0, 1) 0 .exit ∨
    (name e = .own 1 0 0 0 ∧ G.ev e = .own 1 (1, 0) 0 (.acc ⟨x8, .rmw (.strong (.relaxed, .relaxed) .cta) (.atom g.1 g.2 8) (some .ret) w⟩)) ∨
    G.ev e = .own 1 (1, 1) 0 .exit := by
  rcases Prog.name_cases hn (no_unit f g u w) e with ⟨l, -, he⟩ | ⟨t, i, k, j, y, hne, hy, he⟩
  · exact .inl ⟨l, he⟩
  · unfold ownAt at hy
    fin_cases t <;> rcases i with _ | _ | i <;> rcases k with _ | _ | k <;> rcases j with _ | j <;>
      simp [runsF, atomRecs] at hy <;> subst hy <;> simp [he, hne]

/-- **No update is lost at any byte**: in every admitted execution, at every byte one atomic reads the other's write
(S:7429–7436). -/
theorem no_lost_byte_of (hinj : Function.Injective name) (h : G.Admitted) {a b : E}
    (ha : ∃ x, G.ev a = .own 0 (0, 0) 0 x) (hb : ∃ y, G.ev b = .own 1 (1, 0) 0 y) (l : XLoc) :
    G.rf a l b ∨ G.rf b l a := by
  obtain ⟨x, ha⟩ := ha
  obtain ⟨y, hb⟩ := hb
  obtain ⟨na, ea⟩ : name a = .own 0 0 0 0 ∧
      G.ev a = .own 0 (0, 0) 0 (.acc ⟨x8, .rmw (.strong (.relaxed, .relaxed) .cta) (.atom f.1 f.2 8) (some .ret) u⟩) := by
    rcases ev_cases hn a with ⟨l', he⟩ | h0 | he | ⟨-, he⟩ | he
    all_goals first | exact h0 | (rw [ha] at he; simp at he)
  obtain ⟨nb, eb⟩ : name b = .own 1 0 0 0 ∧
      G.ev b = .own 1 (1, 0) 0 (.acc ⟨x8, .rmw (.strong (.relaxed, .relaxed) .cta) (.atom g.1 g.2 8) (some .ret) w⟩) := by
    rcases ev_cases hn b with ⟨l', he⟩ | ⟨-, he⟩ | he | h1 | he
    all_goals first | exact h1 | (rw [hb] at he; simp at he)
  have writers : ∀ e, G.Writes e → G.IsInit e ∨ e = a ∨ e = b := fun e hw => by
    rcases ev_cases hn e with ⟨l', he⟩ | ⟨hne, -⟩ | he | ⟨hne, -⟩ | he
    · exact .inl ⟨_, _, he⟩
    · exact .inr (.inl (hinj (hne.trans na.symm)))
    · simp [Exec.Writes, Exec.acc?, he] at hw
    · exact .inr (.inr (hinj (hne.trans nb.symm)))
    · simp [Exec.Writes, Exec.acc?, he] at hw
  have rda : G.Reads a := by simp [Exec.Reads, Exec.acc?, ea, Op.reads]
  have rdb : G.Reads b := by simp [Exec.Reads, Exec.acc?, eb, Op.reads]
  have wra : G.Writes a := by simp [Exec.Writes, Exec.acc?, ea, Op.writes]
  have wrb : G.Writes b := by simp [Exec.Writes, Exec.acc?, eb, Op.writes]
  have ina : G.In a l := by simp [Exec.In, Exec.fp, Ev.fp, ea, mem_x8]
  have inb : G.In b l := by simp [Exec.In, Exec.fp, Ev.fp, eb, mem_x8]
  have sab : G.AtomicWith a b :=
    (MorallyStrong.of_cta ea eb (Subsingleton.elim _ _) rfl rfl).atomic
  have sba : G.AtomicWith b a :=
    (MorallyStrong.of_cta eb ea (Subsingleton.elim _ _) rfl rfl).atomic
  have hne : a ≠ b := ne_of_ev ea eb (by simp)
  obtain ⟨w0, h0⟩ := h.wf.rf_total a l rda ina
  obtain ⟨w1, h1⟩ := h.wf.rf_total b l rdb inb
  have c0 := (h.rmw_source h0 wra).1
  have c1 := (h.rmw_source h1 wrb).1
  rcases writers w0 (h.wf.rf_wf _ _ _ h0).1 with i0 | rfl | rfl
  · rcases writers w1 (h.wf.rf_wf _ _ _ h1).1 with i1 | rfl | rfl
    · -- both read the initial write: the later in coherence lost the earlier's update
      rcases h.wf.co_total a b wra wrb ⟨l, ina, inb⟩ hne with c | c
      · have c1a : G.co w1 a := h.wf.co_init w1 a i1 wra
          ⟨l, (h.wf.rf_wf _ _ _ h1).2.2.1, ina⟩ (by rintro rfl; exact not_init_own ea i1)
        exact ((h.rmw_source h1 wrb).2 a sab
          ⟨c1a, c⟩).elim
      · have c0b : G.co w0 b := h.wf.co_init w0 b i0 wrb
          ⟨l, (h.wf.rf_wf _ _ _ h0).2.2.1, inb⟩ (by rintro rfl; exact not_init_own eb i0)
        exact ((h.rmw_source h0 wra).2 b sba
          ⟨c0b, c⟩).elim
    · exact .inl h1
    · exact (h.wf.co_irrefl _ c1).elim
  · exact (h.wf.co_irrefl _ c0).elim
  · exact .inr h0

end

/-- **No update is lost at any byte**: in every admitted execution of every complete run, at every byte the atomic of
thread 0 (its record 0) and that of thread 1 read one another's write. -/
theorem no_lost_byte {runs : Fin 2 → List (StepOut XLoc)} (hc : P.Complete runs) {E : Type}
    {G : Exec (ids (Fin 2) Unit Unit XLoc) E} (hx : P.Executes runs G) (h : G.Admitted) {a b : E}
    (ha : ∃ x, G.ev a = .own 0 (0, 0) 0 x) (hb : ∃ y, G.ev b = .own 1 (1, 0) 0 y) (l : XLoc) :
    G.rf a l b ∨ G.rf b l a := by
  obtain ⟨f, g, u, w, rfl⟩ := runs_eq hc
  obtain ⟨name, hinj, -, hn, -⟩ := hx
  exact no_lost_byte_of hn hinj h ha hb l

end Atom2

namespace AtomMixed

def P : Prog (Fin 2) (Fin 2) Unit XLoc (Fin 1) :=
  { env := fun t => if t = 0 then atomEnv .global .gpu 8 1 (.imm 0) else atomEnv .global .gpu 4 1 (.imm 0), cta := id,
    clu := fun _ => (), init := fun _ => .num 0, space := fun _ => .global, home := fun _ => 0,
    answer := fun _ => none }

def x4 : List XLoc := [.x 0, .x 1, .x 2, .x 3]

def runsF (f g : AtomOp × List Nat) (u w : Val) : Fin 2 → List (StepOut XLoc) :=
  fun t => if t = 0 then atomRecs f.1 f.2 8 x8 .gpu u else atomRecs g.1 g.2 4 x4 .gpu w

theorem runs_eq {runs : Fin 2 → List (StepOut XLoc)} (hc : P.Complete runs) : ∃ f g u w, runs = runsF f g u w := by
  obtain ⟨s0, g0, e0⟩ := hc.run (Prog.not_cancels fun _ => rfl) 0
  obtain ⟨s1, g1, e1⟩ := hc.run (Prog.not_cancels fun _ => rfl) 1
  obtain ⟨f, u, l, hf, hl⟩ := atom_thread g0 e0
  obtain ⟨g, w, l', hg, hl'⟩ := atom_thread g1 e1
  obtain rfl := bytes_of hl (show (P.env 0).bytes (.sp .global) 8 8 0 = some x8 by decide)
  obtain rfl := bytes_of hl' (show (P.env 1).bytes (.sp .global) 4 4 0 = some x4 by decide)
  refine ⟨f, g, u, w, funext fun t => ?_⟩
  fin_cases t
  · exact hf
  · exact hg

theorem no_unit (f g : AtomOp × List Nat) (u w : Val) (t : Fin 2) (i : Nat) (r : StepOut XLoc)
    (h : (runsF f g u w t)[i]? = some r) : r.unit = [] := by
  have : ∀ r ∈ runsF f g u w t, r.unit = [] := by fin_cases t <;> simp [runsF, atomRecs]
  exact this r (List.mem_of_getElem? h)

section
variable {f g : AtomOp × List Nat} {u w : Val} {E : Type} {G : Exec (ids (Fin 2) (Fin 2) Unit XLoc) E}
  {name : E → Name (Fin 2) XLoc} (hn : ∀ e, P.evAt (runsF f g u w) (name e) = some ((G.ev e).mapE name))
include hn

abbrev ev0 : Event (ids (Fin 2) (Fin 2) Unit XLoc) E :=
  .own 0 (0, 0) 0 (.acc ⟨x8, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom f.1 f.2 8) (some .ret) u⟩)
abbrev ev1 : Event (ids (Fin 2) (Fin 2) Unit XLoc) E :=
  .own 1 (1, 0) 0 (.acc ⟨x4, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom g.1 g.2 4) (some .ret) w⟩)

/-- What each event is, by its name: an initial value, an atomic, an exit. -/
theorem ev_cases (e : E) : (∃ l, G.ev e = .init l (.num 0)) ∨ (name e = .own 0 0 0 0 ∧ G.ev e = ev0 (f := f) (u := u)) ∨
    G.ev e = .own 0 (0, 1) 0 .exit ∨ (name e = .own 1 0 0 0 ∧ G.ev e = ev1 (g := g) (w := w)) ∨
    G.ev e = .own 1 (1, 1) 0 .exit := by
  rcases Prog.name_cases hn (no_unit f g u w) e with ⟨l, -, he⟩ | ⟨t, i, k, j, y, hne, hy, he⟩
  · exact .inl ⟨l, he⟩
  · unfold ownAt at hy
    fin_cases t <;> rcases i with _ | _ | i <;> rcases k with _ | _ | k <;> rcases j with _ | j <;>
      simp [runsF, atomRecs] at hy <;> subst hy <;> simp [he, hne]

/-- The two atomics overlap at byte 0, not completely (byte 4): not morally strong (S:7108). -/
theorem not_strong {a b : E} (ha : G.ev a = ev0 (f := f) (u := u)) (hb : G.ev b = ev1 (g := g) (w := w)) :
    ¬G.MorallyStrong a b ∧ ¬G.MorallyStrong b a := by
  have hs : ¬G.SameFp a b := fun hs => by
    have := (hs (.x 4)).1 (by simp [Exec.In, Exec.fp, Ev.fp, ha, mem_x8])
    simp [Exec.In, Exec.fp, Ev.fp, hb, x4] at this
  have ma : G.IsMemOp a := .inl (by simp [Exec.Reads, Exec.acc?, ha, Op.reads])
  have mb : G.IsMemOp b := .inl (by simp [Exec.Reads, Exec.acc?, hb, Op.reads])
  exact ⟨fun hm => hs (hm.2.2 ma mb).1, fun hm => hs fun l => ((hm.2.2 mb ma).1 l).symm⟩

theorem race_of (hinj : Function.Injective name) (hcov : ∀ n, (P.evAt (runsF f g u w) n).isSome → ∃ e, name e = n)
    (h : G.Admitted) : G.Race := by
  obtain ⟨a, ha⟩ := hcov (.own 0 0 0 0) rfl
  obtain ⟨b, hb⟩ := hcov (.own 1 0 0 0) rfl
  have ea : G.ev a = ev0 (f := f) (u := u) := Prog.ev_own hn ha rfl
  have eb : G.ev b = ev1 (g := g) (w := w) := Prog.ev_own hn hb rfl
  have hu : ∀ e i bd, G.ev e ≠ .unit i bd := fun e i bd he' => by
    rcases ev_cases hn e with ⟨l, he⟩ | ⟨-, he⟩ | he | ⟨-, he⟩ | he <;> rw [he] at he' <;> cases he'
  have hf : ∀ e, ¬G.IsMbarInit e := fun e ⟨t, r, k, fp, c, he'⟩ => by
    rcases ev_cases hn e with ⟨l, he⟩ | ⟨-, he⟩ | he | ⟨-, he⟩ | he <;> rw [he] at he' <;> cases he'
  have hrel : ∀ e, G.rel e = false := fun e => by
    rcases ev_cases hn e with ⟨l, he⟩ | ⟨-, he⟩ | he | ⟨-, he⟩ | he <;> simp [Exec.rel, he, Op.rel, Exec.acc?]
  have haf : ∀ e, G.tcAfterFence e = false := fun e => by
    rcases ev_cases hn e with ⟨l, he⟩ | ⟨-, he⟩ | he | ⟨-, he⟩ | he <;> simp [Exec.tcAfterFence, he]
  have hj : ∀ e s, ¬G.Joins e s := fun e s ⟨hg, _⟩ => by
    rcases ev_cases hn e with ⟨l, he⟩ | ⟨-, he⟩ | he | ⟨-, he⟩ | he <;> simp [Exec.upd?, he, Exec.acc?] at hg
  /- An observation from either atomic: its only other reader is not morally strong with it, and an atomic reading
  itself would read its own write (No Thin Air). -/
  have no_obs : ∀ x z, (x = a ∨ x = b) → ¬G.Obs x z := fun x z hx ho => by
    obtain ⟨r, l, hrf, hm⟩ := obs_first_ms ho
      (by rcases hx with rfl | rfl <;> simp [Exec.obj, ea, eb, Op.obj, Upd.obj, Exec.acc?])
    have hr := (h.wf.rf_wf _ _ _ hrf).2.1
    rcases ev_cases hn r with ⟨l', he⟩ | ⟨hnr, -⟩ | he | ⟨hnr, -⟩ | he
    · simp [Exec.Reads, Exec.acc?, he] at hr
    · obtain rfl := hinj (hnr.trans ha.symm)
      rcases hx with rfl | rfl
      · exact h.rf_self hrf (not_init_own ea)
      · exact (not_strong hn ea eb).2 hm
    · simp [Exec.Reads, Exec.acc?, he] at hr
    · obtain rfl := hinj (hnr.trans hb.symm)
      rcases hx with rfl | rfl
      · exact (not_strong hn ea eb).1 hm
      · exact h.rf_self hrf (not_init_own eb)
    · simp [Exec.Reads, Exec.acc?, he] at hr
  have hab : ¬G.Cause a b := fun hc => by
    rcases cause_closed (fun e => ∃ r k x, G.ev e = .own 0 r k x) (fun _ _ ha h => po_thread ha h)
      (fun x _ => hrel x) hu hf haf hj h.wf.sc_wf ⟨_, _, _, ea⟩ hc with ⟨r, k, x, he⟩ | ⟨z, ho⟩
    · rw [eb] at he; simp at he
    · exact no_obs a z (.inl rfl) ho
  have hba : ¬G.Cause b a := fun hc => by
    rcases cause_closed (fun e => ∃ r k x, G.ev e = .own 1 r k x) (fun _ _ ha h => po_thread ha h)
      (fun x _ => hrel x) hu hf haf hj h.wf.sc_wf ⟨_, _, _, eb⟩ hc with ⟨r, k, x, he⟩ | ⟨z, ho⟩
    · rw [ea] at he; simp at he
    · exact no_obs b z (.inr rfl) ho
  refine ⟨.x 0, a, b, by simp [Exec.Writes, Exec.acc?, ea, Op.writes],
    .inl (by simp [Exec.Reads, Exec.acc?, eb, Op.reads]), not_init_own ea, not_init_own eb,
    by simp [Exec.In, Exec.fp, Ev.fp, ea, mem_x8], by simp [Exec.In, Exec.fp, Ev.fp, eb, x4],
    ?_, ?_, hab, hba, Exec.not_sameWrite_of_reads (.inr (by simp [Exec.Reads, Exec.acc?, eb, Op.reads]))⟩
  · rintro ⟨i, hi, -⟩; rw [unitOf_none hu] at hi; cases hi
  · rintro (hm | ⟨ho, -⟩)
    · exact (not_strong hn ea eb).1 hm
    · simp [Exec.obj, ea, Op.obj, Upd.obj, Exec.acc?] at ho

end

/-- **The mixed-width atomics race**: every admitted execution of every complete run has a data race, PTX's mixed-size
data race (S:7124–7129). -/
theorem mixed_race {runs : Fin 2 → List (StepOut XLoc)} (hc : P.Complete runs) {E : Type}
    {G : Exec (ids (Fin 2) (Fin 2) Unit XLoc) E} (hx : P.Executes runs G) (h : G.Admitted) : G.Race := by
  obtain ⟨f, g, u, w, rfl⟩ := runs_eq hc
  obtain ⟨name, hinj, hcov, hn, -⟩ := hx
  exact race_of hn hinj hcov h

end AtomMixed

/-! ## `tear-st-v2-b64-ld-v4-b32-shared`

`litmus/memory/tear-st-v2-b64-ld-v4-b32-shared.litmus` (expect `bad`): `block 2`; `.shared .align 16 .u64 x[2]`; lane 0:
`st.shared.u64 [x], 0; st.shared.u64 [x+8], 0; barrier.sync 0; mov.u32 %r1, 1; mov.u64 %rd1, 1;
st.relaxed.cta.shared.v2.b64 [x], {%rd1, %rd1}`; lane 1: `barrier.sync 0; ld.relaxed.cta.shared.v4.b32 {%r2, %r3, %r4,
%r5}, [x]`. The store's elements (8 bytes each) and the load's (4 bytes each) overlap partially (S:7097–7108), and
nothing after the barrier orders them: a mixed-size data race (S:7118–7129). `x` is the shared window's offset 0
(`Src.shared`); the two lanes are one warp's, meeting at its instance of `barrier.sync 0` (`Env.meet`), at one line:
lane 1's code starts with two `mov.u32 %r1, 0` (unread) so that its `barrier.sync 0` is lane 0's line 2 (`MeetOk`,
D-WARP): the program stands for a variant whose lanes join one body at the barrier; the litmus file's two bodies put the
barriers at two lines of its one code, undefined, so bad as well. -/

namespace Tear

inductive Loc
  | x (i : Fin 16)
  | barrier (b : BarId)
  | meet (k : Nat)
  deriving DecidableEq

instance : Inhabited Loc := ⟨.x 0⟩

def locate (_ : Win) (al n : Nat) : Option Loc := if h : n % al = 0 ∧ n < 16 then some (.x ⟨n, h.2⟩) else none

/-- `%rd1`, `%r1`, `%r2`–`%r5`. -/
abbrev Reg := Fin 6

def code (t : Fin 2) : List (Instr Reg) :=
  if t = 0 then
    [.st .weak (.sp .shared) 8 (.shared 0) [.imm 0], .st .weak (.sp .shared) 8 (.shared 8) [.imm 0],
     .bar (.imm 0) (.imm 0) .sync, .alu .mov 1 [.imm 1], .alu .mov 0 [.imm 1],
     .st (.strong .relaxed .cta) (.sp .shared) 8 (.shared 0) [.reg 0, .reg 0], .exit]
  else [.alu .mov 1 [.imm 0], .alu .mov 1 [.imm 0], .bar (.imm 0) (.imm 0) .sync,
    .ld (.strong .relaxed .cta) (.sp .shared) 4 [2, 3, 4, 5] (.shared 0), .exit]

def env (t : Fin 2) : Env Reg Loc :=
  { code := (code t).map (none, ·), tid := t, locate, round := fun _ => default, wgLanes := 3, ctaSize := 32, cluSize := 2, leader := fun _ => 0, policy := cachePolicies.contains,
    bar := .barrier, meet := fun _ => .meet }

/-- Initial values: `x` holds leftover contents (S:4177–4179); a CTA barrier its first phase, and a meeting instance,
no arrivals. -/
def init : Loc → Val
  | .x _ => .leftover
  | .barrier _ => .bar ⟨[], 0, (0, none), 0⟩
  | .meet .. => .arrived 0

def P : Prog (Fin 2) Unit Unit Loc Reg :=
  { env, cta := fun _ => (), clu := fun _ => (), init, space := fun _ => .shared, home := fun _ => (),
    answer := fun _ => none }

/-- Bytes `a … a+k-1` of `x`. -/
def xs (a k : Nat) : List Loc := (List.range k).filterMap fun i => locate .generic 1 (a + i)

/-- A lane's `barrier.sync 0` at line `pc`: its warp's rendezvous (`i`: the instance it meets, what its arrival and its
wait at the instance's word read), then its arrival at the barrier's word with its weight `wt` (`weight`: lane 0 31,
lane 1 one) of the CTA's 32, and its wait for the phase it joined (reading `u`, `w`). -/
def bar (pc : Nat) (i : Told) (u w : Val) (wt : Nat) : StepOut Loc :=
  ⟨[[.meet (.meet 0) { site := pc } i.ins,
      .acc ⟨[.meet 0], .rmw .weak .rendezvousArrive none (i.own 0)⟩],
    [.acc ⟨[.meet 0], .read .weak (.wait (.reached 2)) (i.own 1)⟩],
    [.acc ⟨[.barrier 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 32 wt) none u⟩],
    [.acc ⟨[.barrier 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩]], []⟩

def recs0 (i : Told) (u w : Val) : List (StepOut Loc) :=
  [⟨[[.acc ⟨(xs 0 8), .write .weak 0⟩]], []⟩, ⟨[[.acc ⟨(xs 8 8), .write .weak 0⟩]], []⟩, bar 2 i u w 31, ⟨[], []⟩, ⟨[], []⟩,
   ⟨[[.acc ⟨(xs 0 8), .write (.strong .relaxed .cta) 1⟩, .acc ⟨(xs 8 8), .write (.strong .relaxed .cta) 1⟩]], []⟩,
   ⟨[[.exit]], []⟩]

def recs1 (i : Told) (u w v0 v1 v2 v3 : Val) : List (StepOut Loc) :=
  [⟨[], []⟩, ⟨[], []⟩, bar 2 i u w 1,
   ⟨[[.acc ⟨(xs 0 4), .read (.strong .relaxed .cta) .ret v0⟩, .acc ⟨(xs 4 4), .read (.strong .relaxed .cta) .ret v1⟩,
      .acc ⟨(xs 8 4), .read (.strong .relaxed .cta) .ret v2⟩, .acc ⟨(xs 12 4), .read (.strong .relaxed .cta) .ret v3⟩]],
    []⟩,
   ⟨[[.exit]], []⟩]

theorem bytes8 (a : Nat) (ha : a = 0 ∨ a = 8) : (env 0).bytes (.sp .shared) 8 8 a = some (xs a 8) := by
  rcases ha with rfl | rfl <;> decide

theorem elems8 : (env 0).elems (.sp .shared) 8 2 0 = some [xs 0 8, xs 8 8] := by decide

theorem elems4 : (env 1).elems (.sp .shared) 4 4 0 = some [xs 0 4, xs 4 4, xs 8 4, xs 12 4] := by decide

set_option maxHeartbeats 2000000 in
theorem thread0 {rs : List (StepOut Loc)} {s : TState Reg} (g0 : Run (env 0) (env 0).start rs s)
    (hx : Exited (env 0) s) (pass : ∀ r ∈ rs, r.fails = false) : ∃ i u w, rs = recs0 i u w := by
  obtain ⟨r, rs, hrs, s1, h1, g1⟩ := run_cons g0 hx (by rfl); subst hrs; clear g0
  obtain ⟨l, rfl, hl, rfl⟩ := valid_st (by rfl) h1
  obtain rfl := bytes_of hl (bytes8 0 (.inl rfl))
  obtain ⟨r, rs, hrs, s1, h1, g2⟩ := run_cons g1 hx (by rfl); subst hrs; clear g1
  obtain ⟨l, rfl, hl, rfl⟩ := valid_st (by rfl) h1
  obtain rfl := bytes_of hl (bytes8 8 (.inr rfl))
  obtain ⟨r, rs, hrs, s1, h1, g3⟩ := run_cons g2 hx (by rfl); subst hrs; clear g2
  obtain ⟨i, u, w, rfl, rfl⟩ := valid_barSync (by rfl) h1 (pass _ (by simp))
  obtain ⟨r, rs, hrs, s1, h1, g4⟩ := run_cons g3 hx (by rfl); subst hrs; clear g3
  obtain ⟨rfl, -, rfl⟩ := valid_alu (by rfl) h1
  obtain ⟨r, rs, hrs, s1, h1, g5⟩ := run_cons g4 hx (by rfl); subst hrs; clear g4
  obtain ⟨rfl, -, rfl⟩ := valid_alu (by rfl) h1
  obtain ⟨r, rs, hrs, s1, h1, g6⟩ := run_cons g5 hx (by rfl); subst hrs; clear g5
  obtain ⟨_, _, h⟩ := valid_line (by rfl) h1
  obtain ⟨rfl, rfl⟩ := Instr.step_st h elems8
  obtain ⟨r, rs, hrs, s1, h1, g7⟩ := run_cons g6 hx (by rfl); subst hrs; clear g6
  obtain ⟨rfl, rfl⟩ := valid_exit (by rfl) h1
  obtain ⟨rfl, -⟩ := run_exited g7 (by rfl)
  refine ⟨i, u, w, ?_⟩
  simp [recs0, bar, syncEvs, barEvs, meetEv, env, Env.start, TState.num, TState.val, TState.set, TState.adv,
    AluOp.apply] <;> first | rfl | exact ⟨by decide, by decide⟩

set_option maxHeartbeats 2000000 in
theorem thread1 {rs : List (StepOut Loc)} {s : TState Reg} (g0 : Run (env 1) (env 1).start rs s)
    (hx : Exited (env 1) s) (pass : ∀ r ∈ rs, r.fails = false) : ∃ i u w v0 v1 v2 v3, rs = recs1 i u w v0 v1 v2 v3 := by
  obtain ⟨r, rs, hrs, s1, h1, g1⟩ := run_cons g0 hx (by rfl); subst hrs; clear g0
  obtain ⟨rfl, -, rfl⟩ := valid_alu (by rfl) h1
  obtain ⟨r, rs, hrs, s1, h1, g2⟩ := run_cons g1 hx (by rfl); subst hrs; clear g1
  obtain ⟨rfl, -, rfl⟩ := valid_alu (by rfl) h1
  obtain ⟨r, rs, hrs, s1, h1, g3⟩ := run_cons g2 hx (by rfl); subst hrs; clear g2
  obtain ⟨i, u, w, rfl, rfl⟩ := valid_barSync (by rfl) h1 (pass _ (by simp))
  obtain ⟨r, rs, hrs, s1, h1, g4⟩ := run_cons g3 hx (by rfl); subst hrs; clear g3
  obtain ⟨ld, _, h⟩ := valid_line (by rfl) h1
  obtain ⟨rfl, rfl⟩ := Instr.step_ld h elems4
  obtain ⟨r, rs, hrs, s1, h1, g5⟩ := run_cons g4 hx (by rfl); subst hrs; clear g4
  obtain ⟨rfl, rfl⟩ := valid_exit (by rfl) h1
  obtain ⟨rfl, -⟩ := run_exited g5 (by rfl)
  exact ⟨i, u, w, ld.own 0, ld.own 1, ld.own 2, ld.own 3, by
    simp [recs1, bar, syncEvs, barEvs, meetEv, env, Env.start, TState.num, TState.val, TState.set, TState.adv,
      AluOp.apply] <;> first | rfl | exact ⟨by decide, by decide⟩⟩

def runsT (i : Told) (u w : Val) (i' : Told) (u' w' v0 v1 v2 v3 : Val) : Fin 2 → List (StepOut Loc) :=
  fun t => if t = 0 then recs0 i u w else recs1 i' u' w' v0 v1 v2 v3

theorem runs_eq {runs : Fin 2 → List (StepOut Loc)} (hc : P.Complete runs) (pass : ∀ t, ∀ r ∈ runs t, r.fails = false) :
    ∃ i u w i' u' w' v0 v1 v2 v3, runs = runsT i u w i' u' w' v0 v1 v2 v3 := by
  obtain ⟨s0, g0, e0⟩ := hc.run (Prog.not_cancels fun _ => rfl) 0
  obtain ⟨s1, g1, e1⟩ := hc.run (Prog.not_cancels fun _ => rfl) 1
  obtain ⟨i, u, w, h0⟩ := thread0 g0 e0 (pass 0)
  obtain ⟨i', u', w', v0, v1, v2, v3, h1⟩ := thread1 g1 e1 (pass 1)
  refine ⟨i, u, w, i', u', w', v0, v1, v2, v3, funext fun t => ?_⟩
  fin_cases t
  · exact h0
  · exact h1

theorem no_unit {i : Told} {u w : Val} {i' : Told} {u' w' v0 v1 v2 v3 : Val} (t : Fin 2) (k : Nat) (r : StepOut Loc)
    (h : (runsT i u w i' u' w' v0 v1 v2 v3 t)[k]? = some r) : r.unit = [] := by
  have : ∀ r ∈ runsT i u w i' u' w' v0 v1 v2 v3 t, r.unit = [] := by fin_cases t <;> simp [runsT, recs0, recs1, bar]
  exact this r (List.mem_of_getElem? h)

/-- The bytes of the store's first element, and the load's elements: membership decided. -/
theorem in_xs08 : ∀ l ∈ xs 0 8, ∃ n, l = .x n := by decide

section
variable {n0 n1 : Told} {u w u' w' v0 v1 v2 v3 : Val} {E : Type} {G : Exec (ids (Fin 2) Unit Unit Loc) E}
  {name : E → Name (Fin 2) Loc} (hn : ∀ e, P.evAt (runsT n0 u w n1 u' w' v0 v1 v2 v3) (name e) = some ((G.ev e).mapE name))
include hn

set_option maxHeartbeats 2000000 in
/-- What each event is: an initial value, or a thread's event at its record and stage. -/
theorem ev_cases (e : E) : (∃ l, G.ev e = .init l (init l)) ∨
    G.ev e = .own 0 (0, 0) 0 (.acc ⟨(xs 0 8), .write .weak 0⟩) ∨ G.ev e = .own 0 (0, 1) 0 (.acc ⟨(xs 8 8), .write .weak 0⟩) ∨
    G.ev e = .own 0 (0, 2) 0 (.meet (.meet 0) { site := 2 } n0.ins) ∨
    G.ev e = .own 0 (0, 2) 0 (.acc ⟨[.meet 0], .rmw .weak .rendezvousArrive none (n0.own 0)⟩) ∨
    G.ev e = .own 0 (0, 2) 1 (.acc ⟨[.meet 0], .read .weak (.wait (.reached 2)) (n0.own 1)⟩) ∨
    G.ev e = .own 0 (0, 2) 2 (.acc ⟨[.barrier 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 32 31) none u⟩) ∨
    G.ev e = .own 0 (0, 2) 3 (.acc ⟨[.barrier 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩) ∨
    G.ev e = .own 0 (0, 5) 0 (.acc ⟨(xs 0 8), .write (.strong .relaxed .cta) 1⟩) ∨
    G.ev e = .own 0 (0, 5) 0 (.acc ⟨(xs 8 8), .write (.strong .relaxed .cta) 1⟩) ∨
    G.ev e = .own 0 (0, 6) 0 .exit ∨
    G.ev e = .own 1 (1, 2) 0 (.meet (.meet 0) { site := 2 } n1.ins) ∨
    G.ev e = .own 1 (1, 2) 0 (.acc ⟨[.meet 0], .rmw .weak .rendezvousArrive none (n1.own 0)⟩) ∨
    G.ev e = .own 1 (1, 2) 1 (.acc ⟨[.meet 0], .read .weak (.wait (.reached 2)) (n1.own 1)⟩) ∨
    G.ev e = .own 1 (1, 2) 2 (.acc ⟨[.barrier 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 32 1) none u'⟩) ∨
    G.ev e = .own 1 (1, 2) 3 (.acc ⟨[.barrier 0], .read (.strong .acquire .cta) (.wait (.past u'.phase)) w'⟩) ∨
    G.ev e = .own 1 (1, 3) 0 (.acc ⟨(xs 0 4), .read (.strong .relaxed .cta) .ret v0⟩) ∨
    G.ev e = .own 1 (1, 3) 0 (.acc ⟨(xs 4 4), .read (.strong .relaxed .cta) .ret v1⟩) ∨
    G.ev e = .own 1 (1, 3) 0 (.acc ⟨(xs 8 4), .read (.strong .relaxed .cta) .ret v2⟩) ∨
    G.ev e = .own 1 (1, 3) 0 (.acc ⟨(xs 12 4), .read (.strong .relaxed .cta) .ret v3⟩) ∨
    G.ev e = .own 1 (1, 4) 0 .exit := by
  rcases Prog.name_cases hn no_unit e with ⟨l, -, he⟩ | ⟨t, i, k, j, y, -, hy, he⟩
  · exact .inl ⟨l, he⟩
  · unfold ownAt at hy
    fin_cases t <;> rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> rcases k with _ | _ | _ | _ | k <;>
      rcases j with _ | _ | _ | _ | j <;> simp [runsT, recs0, recs1, bar] at hy <;> subst hy <;> simp [he]

-- A fact of every event, decided event by event.
set_option hygiene false in
macro "by_ev" e:ident : tactic => `(tactic| (
  rcases ev_cases hn $e:ident with
    ⟨l, he⟩ | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he))

/-- Thread `t`'s events from record `k` on: closed under program order. -/
def From (G : Exec (ids (Fin 2) Unit Unit Loc) E) (t : Fin 2) (k : Nat) (e : E) : Prop :=
  ∃ r j x, G.ev e = .own t r j x ∧ k ≤ r.2

omit hn in
theorem from_po (hro : G.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2) (t : Fin 2) (k : Nat) (a b : E) (ha : From G t k a)
    (h : G.po a b) : From G t k b := by
  obtain ⟨r, j, x, ha, hk⟩ := ha
  obtain ⟨t', r1, r2, k1, k2, x1, y, ha', hb, hro'⟩ := h
  rw [ha] at ha'; cases ha'
  refine ⟨r2, k2, y, hb, ?_⟩
  rcases hro' with h' | ⟨rfl, -⟩
  · rw [hro] at h'; exact le_trans hk (Nat.le_of_lt h'.2)
  · exact hk

/-- No event releases after the barrier: thread 0's from its record 5, thread 1's from its record 3. -/
theorem from_rel (t : Fin 2) (x : E) (hx : From G t (if t = 0 then 5 else 3) x) : G.rel x = false := by
  obtain ⟨r, j, x', hx, hk⟩ := hx
  by_ev x <;> simp [Exec.rel, he, Op.rel, Exec.acc?] <;> rw [he] at hx <;> cases hx <;> simp at hk

theorem facts : (∀ e i b, G.ev e ≠ .unit i b) ∧ (∀ e, ¬G.IsMbarInit e) ∧
    (∀ e, G.tcAfterFence e = false) ∧ ∀ e s, ¬G.Joins e s := by
  refine ⟨fun e i b he' => ?_, fun e ⟨t, r, k, fp, c, he'⟩ => ?_, fun e => ?_, fun e s ⟨hg, _⟩ => ?_⟩
  · by_ev e <;> rw [he] at he' <;> cases he'
  · by_ev e <;> rw [he] at he' <;> cases he'
  · by_ev e <;> simp [Exec.tcAfterFence, he]
  · by_ev e <;> simp [Exec.upd?, Exec.acc?, he] at hg

/-- **The race**: in every well-formed execution of the runs, the store's first element (bytes 0–7) and the load's
first element (bytes 0–3) race at byte `x 0`. -/
theorem race_of (hcov : ∀ n, (P.evAt (runsT n0 u w n1 u' w' v0 v1 v2 v3) n).isSome → ∃ e, name e = n)
    (hro : G.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2) (h : G.WF) : G.Race := by
  obtain ⟨hu, hf, haf, hj⟩ := facts hn
  obtain ⟨a, ha⟩ := hcov (.own 0 5 0 0) rfl
  obtain ⟨b, hb⟩ := hcov (.own 1 3 0 0) rfl
  have ea : G.ev a = .own 0 (0, 5) 0 (.acc ⟨(xs 0 8), .write (.strong .relaxed .cta) 1⟩) := Prog.ev_own hn ha rfl
  have eb : G.ev b = .own 1 (1, 3) 0 (.acc ⟨(xs 0 4), .read (.strong .relaxed .cta) .ret v0⟩) := Prog.ev_own hn hb rfl
  /- The store's first element and any reader of one of its bytes are not of one footprint. -/
  have not_strong : ∀ r l, G.Reads r → G.In r l → G.In a l → ¬G.MorallyStrong a r := fun r l hr hrl hal' hm => by
    have hs := (hm.2.2 (.inr (by simp [Exec.Writes, Exec.acc?, ea, Op.writes])) (.inl hr)).1
    have hx : ∀ n : Fin 16, (Loc.x n ∈ xs 0 8 ↔ G.In r (.x n)) := fun n => by
      rw [← hs (.x n)]; simp [Exec.In, Exec.fp, Ev.fp, ea]
    have hl : l ∈ xs 0 8 := by simpa [Exec.In, Exec.fp, Ev.fp, ea] using hal'
    by_ev r <;> simp [Exec.Reads, Exec.acc?, he, Op.reads] at hr <;>
      simp only [Exec.In, Exec.fp, Ev.fp, he, List.mem_singleton] at hrl hx
    · subst hrl; exact absurd hl (by decide)
    · subst hrl; exact absurd hl (by decide)
    · subst hrl; exact absurd hl (by decide)
    · subst hrl; exact absurd hl (by decide)
    · subst hrl; exact absurd hl (by decide)
    · subst hrl; exact absurd hl (by decide)
    · subst hrl; exact absurd hl (by decide)
    · subst hrl; exact absurd hl (by decide)
    · exact absurd ((hx 4).1 (by decide)) (by decide)
    · exact absurd ((hx 0).1 (by decide)) (by decide)
    · exact absurd ((hx 0).1 (by decide)) (by decide)
    · exact absurd ((hx 0).1 (by decide)) (by decide)
  have hab : ¬G.Cause a b := fun hc => by
    rcases cause_closed (From G 0 5) (from_po hro 0 5) (fun x hx => from_rel hn 0 x hx) hu hf haf hj h.sc_wf
      ⟨_, _, _, ea, le_refl _⟩ hc
      with ⟨r, j, x, he, -⟩ | ⟨z, ho⟩
    · rw [eb] at he; simp at he
    · obtain ⟨r, l, hrf, hm⟩ := obs_first_ms ho (by simp [Exec.obj, ea, Op.obj, Exec.acc?])
      obtain ⟨-, hrd, hin, hinr⟩ := h.rf_wf _ _ _ hrf
      exact not_strong r l hrd hinr hin hm
  have hba : ¬G.Cause b a := fun hc => by
    rcases cause_closed (From G 1 3) (from_po hro 1 3) (fun x hx => from_rel hn 1 x hx) hu hf haf hj h.sc_wf
      ⟨_, _, _, eb, le_refl _⟩ hc
      with ⟨r, j, x, he, -⟩ | ⟨z, ho⟩
    · rw [ea] at he; simp at he
    · obtain ⟨r, l, hrf, -⟩ := obs_first ho
      have hw := (h.rf_wf _ _ _ hrf).1
      simp [Exec.Writes, Exec.acc?, eb, Op.writes] at hw
  have ina : G.In a (.x 0) := by simp only [Exec.In, Exec.fp, Ev.fp, ea]; decide
  have inb : G.In b (.x 0) := by simp only [Exec.In, Exec.fp, Ev.fp, eb]; decide
  have rdb : G.Reads b := by simp [Exec.Reads, Exec.acc?, eb, Op.reads]
  refine ⟨.x 0, a, b, by simp [Exec.Writes, Exec.acc?, ea, Op.writes], .inl rdb,
    not_init_own ea, not_init_own eb, ina, inb, ?_, ?_, hab,
    hba, Exec.not_sameWrite_of_reads (.inr rdb)⟩
  · rintro ⟨i, hi, -⟩; rw [unitOf_none hu] at hi; cases hi
  · rintro (hm | ⟨ho, -⟩)
    · exact not_strong b _ rdb inb ina hm
    · simp [Exec.obj, ea, Op.obj, Exec.acc?] at ho

end

/-- **The tear test is racy**: every well-formed execution of every complete run, no line of it having failed, has a data
race, PTX's mixed-size data race (S:7124–7129). -/
theorem mixed_race {runs : Fin 2 → List (StepOut Loc)} (hc : P.Complete runs) {E : Type}
    {G : Exec (ids (Fin 2) Unit Unit Loc) E} (hx : P.Executes runs G) (ok : ¬G.Failed) (h : G.WF) : G.Race := by
  obtain ⟨i, u, w, i', u', w', v0, v1, v2, v3, rfl⟩ := runs_eq hc (hx.quiet ok)
  obtain ⟨name, -, hcov, hn, hro, -⟩ := hx
  exact race_of hn hcov hro h

end Tear


end Lachesis.Decided

#print axioms Lachesis.Decided.obs_first
#print axioms Lachesis.Decided.unitOf_none
#print axioms Lachesis.Decided.not_access
#print axioms Lachesis.Decided.cause_closed
#print axioms Lachesis.Decided.po_thread
#print axioms Lachesis.Decided.ne_of_ev
#print axioms Lachesis.Decided.bytes_of
#print axioms Lachesis.Decided.valid_atom
#print axioms Lachesis.Decided.Cmp3.bytes8
#print axioms Lachesis.Decided.Cmp3.bytes4
#print axioms Lachesis.Decided.Cmp3.thread0
#print axioms Lachesis.Decided.Cmp3.thread1
#print axioms Lachesis.Decided.Cmp3.runs_eq
#print axioms Lachesis.Decided.Cmp3.no_unit
#print axioms Lachesis.Decided.Cmp3.ev_cases
#print axioms Lachesis.Decided.Cmp3.facts
#print axioms Lachesis.Decided.Cmp3.not_strong
#print axioms Lachesis.Decided.Cmp3.race
#print axioms Lachesis.Decided.Cmp3.mixed_race
#print axioms Lachesis.Decided.HighWord.bytes8
#print axioms Lachesis.Decided.HighWord.bytes4
#print axioms Lachesis.Decided.HighWord.mem_b8
#print axioms Lachesis.Decided.HighWord.thread
#print axioms Lachesis.Decided.HighWord.no_unit
#print axioms Lachesis.Decided.HighWord.arrive_obj
#print axioms Lachesis.Decided.HighWord.ev_cases
#print axioms Lachesis.Decided.HighWord.invalid_of
#print axioms Lachesis.Decided.HighWord.invalid
#print axioms Lachesis.Decided.mem_x8
#print axioms Lachesis.Decided.atom_thread
#print axioms Lachesis.Decided.Atom2.runs_eq
#print axioms Lachesis.Decided.Atom2.no_unit
#print axioms Lachesis.Decided.Atom2.ev_cases
#print axioms Lachesis.Decided.Atom2.no_lost_byte_of
#print axioms Lachesis.Decided.Atom2.no_lost_byte
#print axioms Lachesis.Decided.AtomMixed.runs_eq
#print axioms Lachesis.Decided.AtomMixed.no_unit
#print axioms Lachesis.Decided.AtomMixed.ev_cases
#print axioms Lachesis.Decided.AtomMixed.not_strong
#print axioms Lachesis.Decided.AtomMixed.race_of
#print axioms Lachesis.Decided.AtomMixed.mixed_race
#print axioms Lachesis.Decided.Tear.bytes8
#print axioms Lachesis.Decided.Tear.elems8
#print axioms Lachesis.Decided.Tear.elems4
#print axioms Lachesis.Decided.Tear.thread0
#print axioms Lachesis.Decided.Tear.thread1
#print axioms Lachesis.Decided.Tear.runs_eq
#print axioms Lachesis.Decided.Tear.no_unit
#print axioms Lachesis.Decided.Tear.in_xs08
#print axioms Lachesis.Decided.Tear.ev_cases
#print axioms Lachesis.Decided.Tear.from_po
#print axioms Lachesis.Decided.Tear.from_rel
#print axioms Lachesis.Decided.Tear.facts
#print axioms Lachesis.Decided.Tear.race_of
#print axioms Lachesis.Decided.Tear.mixed_race
