import Tests.Decided
import Proofs.Kit.Ranked

/-! # An `allowed` outcome admitted

`Allowed.lean` (at e56fd23c0: a check's, on per-byte memory) restated over the one event type.

`litmus/memory/tear-two-u32-stores-v2-u32-load-global.litmus` (T1122 mode 5, HW+, expect `allowed`): thread 0 of CTA 0
stores 1 to elements 0 and 1 of a zeroed `.global .align 16 .u32 x[4]` by two `st.relaxed.gpu.global.u32`; thread 0 of
CTA 1's `ld.relaxed.gpu.global.v2.u32 {%r2, %r3}, [x]` reads element 0 old (0) and element 1 new (1).

Decoded by hand as a front end would over `Model/Syntax.lean`: grid 2, one thread per CTA, each CTA its own
cluster (no cluster launch: an implicit 1x1x1 cluster, S:1683–1684); `x` at global address 0, its 16 bytes initially
written 0 (as `Decided.Cmp3.P`). The test's instructions are kept, the `mov.u64 %rd1` it never reads included. The
vector load is one record of one stage holding one event per element (`Instr.ld` with two destinations), so program
order does not order its two elements (`Exec.po`).

`allowed`: a complete run of both threads, meeting no warp instance, has an execution (`Prog.Executes`, where a check had
its one execution of the runs, `P.exec runs rf co`) that is admitted (`Ranked.admitted`), and thread 1's run ends with
`%r2 = 0` and `%r3 = 1`. The execution's events are `Node`s, each named by its position in the runs (`name`). The rank:
element 0 of the load, then the store of element 0, the store of element 1, element 1 of the load; element 0 reads the
initial bytes, element 1 the second store's.

facts over `P.exec` (`none_facts`, `perf`, `fp_ld1`, `fp_st1`, `wv_st1`, `rv_ld1`) are read off `ev` here
(`no_unit`, `no_blocks`, and the events' own fields). -/

namespace Lachesis.Allowed.TearTwo

open Lachesis Lachesis.Exec Lachesis.Ranked

set_option linter.unusedSectionVars false

/-- The sixteen bytes of `x`. -/
inductive Loc
  | x (i : Fin 16)
  deriving DecidableEq

instance : Inhabited Loc := ⟨.x 0⟩

/-- `x` at global address 0. -/
def locate (_ : Win) (al n : Nat) : Option Loc := if h : n % al = 0 ∧ n < 16 then some (.x ⟨n, h.2⟩) else none

/-- `%r1`, `%rd1`, `%r2`, `%r3`. -/
abbrev Reg := Fin 4

def code (t : Fin 2) : List (Instr Reg) :=
  if t = 0 then
    [.alu .mov 0 [.imm 1], .alu .mov 1 [.imm 0x100000001], .st (.strong .relaxed .gpu) (.sp .global) 4 (.imm 0) [.reg 0],
     .st (.strong .relaxed .gpu) (.sp .global) 4 (.imm 4) [.reg 0], .exit]
  else [.ld (.strong .relaxed .gpu) (.sp .global) 4 [2, 3] (.imm 0), .exit]

def env (t : Fin 2) : Env Reg Loc :=
  { code := (code t).map (none, ·), tid := 0, locate, round := fun _ => default, wgLanes := 1, ctaSize := 1, cluSize := 1, leader := fun _ => 0, policy := cachePolicies.contains,
    bar := fun _ => default, meet := fun _ _ => default }

def P : Prog (Fin 2) (Fin 2) (Fin 2) Loc Reg :=
  { env, cta := id, clu := id, init := fun _ => .num 0, space := fun _ => .global, home := fun _ => 0,
    answer := fun _ => none }

/-- The bytes of elements 0 and 1. -/
def el0 : List Loc := [.x 0, .x 1, .x 2, .x 3]
def el1 : List Loc := [.x 4, .x 5, .x 6, .x 7]

def el (i : Fin 2) : List Loc := if i = 0 then el0 else el1

def recs0 : List (StepOut Loc) :=
  [⟨[], []⟩, ⟨[], []⟩, ⟨[[.acc ⟨el0, .write (.strong .relaxed .gpu) 1⟩]], []⟩,
   ⟨[[.acc ⟨el1, .write (.strong .relaxed .gpu) 1⟩]], []⟩, ⟨[[.exit]], []⟩]

/-- The load: element 0 reads 0, element 1 reads 1. -/
def recs1 : List (StepOut Loc) :=
  [⟨[[.acc ⟨el0, .read (.strong .relaxed .gpu) .ret (.num 0)⟩, .acc ⟨el1, .read (.strong .relaxed .gpu) .ret (.num 1)⟩]],
    []⟩, ⟨[[.exit]], []⟩]

abbrev runs : Fin 2 → List (StepOut Loc) := fun t => if t = 0 then recs0 else recs1

/-! ## The run -/

theorem valid_of_step {env : Env Reg Loc} {s s' : TState Reg} {r : StepOut Loc} {g : Guard Reg} {i : Instr Reg}
    (told : Told) (pick : Pick) (hc : env.code[s.pc]? = some (g, i)) (h : step env s told pick g i = some (r, s')) :
    Valid env s r s' := by
  unfold Valid; rw [hc]; exact ⟨told, pick, h⟩

set_option maxHeartbeats 1000000 in
/-- Thread 1's run: the load steps with element values 0 and 1, which land in `%r2` and `%r3`. -/
theorem run1 : ∃ s, Run (P.env 1) (P.env 1).start (runs 1) s ∧ Exited (P.env 1) s ∧ s.regs 2 = some 0 ∧
    s.regs 3 = some 1 := by
  apply Exists.intro
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨_, valid_of_step (g := none) (i := .ld (.strong .relaxed .gpu) (.sp .global) 4 [2, 3] (.imm 0))
      { Told.all with own := fun j => .num j } .all rfl rfl, ?_⟩
    exact ⟨_, valid_of_step (g := none) (i := .exit) .all .all rfl rfl, rfl⟩
  · rfl
  · rfl
  · rfl

set_option maxHeartbeats 1000000 in
theorem run0 : ∃ s, Run (P.env 0) (P.env 0).start (runs 0) s ∧ Exited (P.env 0) s := by
  apply Exists.intro
  constructor
  · refine ⟨_, valid_of_step (g := none) (i := .alu .mov 0 [.imm 1]) .all (.all 1) rfl rfl, ?_⟩
    refine ⟨_, valid_of_step (g := none) (i := .alu .mov 1 [.imm 0x100000001]) .all (.all 0x100000001) rfl rfl, ?_⟩
    refine ⟨_, valid_of_step (g := none) (i := .st (.strong .relaxed .gpu) (.sp .global) 4 (.imm 0) [.reg 0]) .all .all rfl rfl, ?_⟩
    refine ⟨_, valid_of_step (g := none) (i := .st (.strong .relaxed .gpu) (.sp .global) 4 (.imm 4) [.reg 0]) .all .all rfl rfl, ?_⟩
    exact ⟨_, valid_of_step (g := none) (i := .exit) .all .all rfl rfl, rfl⟩
  · rfl

theorem complete : P.Complete runs := by
  refine Prog.complete_of fun t => ?_
  fin_cases t
  · exact run0
  · obtain ⟨s, hr, hx, -⟩ := run1
    exact ⟨s, hr, hx⟩

/-- No event of the runs is a meeting: no warp instance is met. -/
theorem met : P.Met runs := by
  intro t i k j l x ins h
  exfalso
  unfold ownAt at h
  fin_cases t <;> rcases i with _ | _ | _ | _ | _ | i <;> rcases k with _ | _ | k <;> rcases j with _ | _ | j <;>
    simp [runs, recs0, recs1] at h

/-! ## The execution -/

/-- The execution's events: the initial bytes, the two stores, the load's two elements, the two exits. -/
inductive Node
  | init (l : Loc)
  | st (i : Fin 2)
  | ld (i : Fin 2)
  | exit (t : Fin 2)
  deriving DecidableEq

abbrev I : Ids := ids (Fin 2) (Fin 2) (Fin 2) Loc

/-- Each event's position in the runs. -/
def name : Node → Name (Fin 2) Loc
  | .init l => .init l
  | .st i => .own 0 (2 + i) 0 0
  | .ld i => .own 1 0 0 i
  | .exit t => .own t (if t = 0 then 4 else 1) 0 0

/-- Each event, as the runs have it. -/
def ev : Node → Event I Node
  | .init l => .init l (.num 0)
  | .st i => .own 0 (0, 2 + i) 0 (.acc ⟨(el i), .write (.strong .relaxed .gpu) 1⟩)
  | .ld i => .own 1 (1, 0) 0 (.acc ⟨(el i), .read (.strong .relaxed .gpu) .ret (.num i)⟩)
  | .exit t => .own t (t, if t = 0 then 4 else 1) 0 .exit

/-- Reads-from: element 0 of the load reads its bytes from their initial writes, element 1 from the second store. -/
def rf (w : Node) (l : Loc) (r : Node) : Prop :=
  (r = .ld 0 ∧ w = .init l ∧ l ∈ el0) ∨ (r = .ld 1 ∧ w = .st 1 ∧ l ∈ el1)

/-- Element 0 of the load (10), the stores (120, 130), thread 0's exit (140), element 1 of the load (201), thread 1's
exit (210). -/
def rk : Node → Nat
  | .init _ => 0
  | .st i => 120 + 10 * i
  | .ld i => if i = 0 then 10 else 201
  | .exit t => if t = 0 then 140 else 210

def G0 : Exec I Node :=
  { ev, ro := fun a b => a.1 = b.1 ∧ a.2 < b.2, rf, co := fun _ _ => False, sc := fun _ _ => False, cta := id, clu := id,
    space := fun _ => .global, home := fun _ => 0, answer := fun _ => none }

/-- Coherence: the rank order of overlapping writes. -/
def co (a b : Node) : Prop := G0.Writes a ∧ G0.Writes b ∧ G0.Overlap a b ∧ rk a < rk b

def G : Exec I Node := { G0 with co }

theorem name_inj : Function.Injective name := by
  intro a b h
  rcases a with l | i | i | t <;> rcases b with l' | j | j | t' <;> (try fin_cases i) <;> (try fin_cases j) <;>
    (try fin_cases t) <;> (try fin_cases t') <;> simp_all [name]

/-- No record of the runs starts a unit. -/
theorem runs_no_unit (t : Fin 2) (i : Nat) (r : StepOut Loc) (h : (runs t)[i]? = some r) : r.unit = [] := by
  have : ∀ r ∈ runs t, r.unit = [] := by fin_cases t <;> simp [runs, recs0, recs1]
  exact this r (List.mem_of_getElem? h)

/-- Every position of the runs names an event. -/
theorem covers (n : Name (Fin 2) Loc) (hn : (P.evAt runs n).isSome) : ∃ e, name e = n := by
  rcases n with l | ⟨t, i, k, j⟩ | ⟨t, i, j⟩
  · exact ⟨.init l, rfl⟩
  · simp only [Prog.evAt, ownAt, Option.isSome_map] at hn
    fin_cases t <;> rcases i with _ | _ | _ | _ | _ | i <;> rcases k with _ | _ | k <;> rcases j with _ | _ | j <;>
      simp [runs, recs0, recs1] at hn <;>
      (first
        | exact ⟨.st 0, rfl⟩ | exact ⟨.st 1, rfl⟩ | exact ⟨.ld 0, rfl⟩
        | exact ⟨.ld 1, rfl⟩ | exact ⟨.exit 0, rfl⟩ | exact ⟨.exit 1, rfl⟩)
  · exfalso
    simp only [Prog.evAt] at hn
    rcases h : (runs t)[i]? with _ | r
    · simp [h] at hn
    · simp [h, runs_no_unit t i r h] at hn

theorem ev_name (e : Node) : P.evAt runs (name e) = some ((G.ev e).mapE name) := by
  rcases e with l | i | i | t <;> (try fin_cases i) <;> (try fin_cases t) <;> rfl

/-- `G` is an execution of the runs. -/
theorem executes : P.Executes runs G := ⟨name, name_inj, covers, ev_name, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The execution is ranked -/

theorem no_unit (e : Node) (i : Node) (b : Access Loc Node .unit) : G.ev e ≠ .unit i b := by
  rcases e with l | i | i | t <;> simp [G, G0, ev]

theorem no_sc (e : Node) : ¬G.ScFence e := by
  rintro ⟨t, r, k, s, h⟩
  rcases e with l | i | i | t <;> simp [G, G0, ev] at h

theorem no_blocks (e : Node) : G.blocks e = false := by
  rcases e with l | i | i | t <;> simp [Exec.blocks, G, G0, ev, Op.blocks, Exec.acc?]

/-- The events covering a byte. -/
theorem in_cases (e : Node) (l : Loc) (h : G.In e l) :
    e = .init l ∨ (e = .st 0 ∧ l ∈ el0) ∨ (e = .st 1 ∧ l ∈ el1) ∨ (e = .ld 0 ∧ l ∈ el0) ∨
      (e = .ld 1 ∧ l ∈ el1) := by
  rcases e with l' | i | i | t <;> (try fin_cases i) <;> (try fin_cases t) <;>
    simp_all [Exec.In, Exec.fp, Ev.fp, G, G0, ev, el]

theorem reads_only (e : Node) (h : G.Reads e) : e = .ld 0 ∨ e = .ld 1 := by
  rcases e with l | i | i | t <;> (try fin_cases i) <;> (try fin_cases t) <;>
    simp_all [Exec.Reads, Exec.acc?, G, G0, ev, Op.reads]

theorem not_init_ld (i : Fin 2) : ¬G.IsInit (.ld i) := by simp [Exec.IsInit, G, G0, ev]

/-- A byte of element 1 has one significance. -/
theorem el1_idx {i j : Nat} {l : Loc} (hi : el1[i]? = some l) (hj : el1[j]? = some l) : i = j := by
  rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;> simp [el1] at hi hj <;> subst hi <;>
    simp at hj ⊢

set_option maxHeartbeats 4000000 in
theorem ranked : Ranked G rk := by
  refine ⟨fun a b hov hne => ?_, fun a b hpo => ?_, fun a b hd => ?_, fun u i hu => ?_,
    fun x y hp => ?_, fun a s hr => (Decided.not_access no_unit a hr.edge).elim,
    fun a b => Iff.rfl, fun a b => ⟨False.elim, fun h => (no_sc a h.1).elim⟩,
    fun a _ ha => (no_sc a ha).elim, fun w l r hrf w' _ hl' hlt => ?_, fun a b hi hb hov hne => ?_,
    fun w l r hrf => ?_, fun r l hr hl => ?_, fun w w' l r h1 h2 => ?_, fun r hr => ?_, fun r a ha hb => ?_⟩
  · obtain ⟨l, ha, hb⟩ := hov
    rcases in_cases a l ha with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      rcases in_cases b l hb with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp_all [rk]
  · obtain ⟨t, r, r', k, k', x, y, ha, hb, hro⟩ := hpo
    rcases a with l | i | i | t₁ <;> rcases b with l' | j | j | t₂ <;> (try fin_cases i) <;> (try fin_cases j) <;>
      (try fin_cases t₁) <;> (try fin_cases t₂) <;> simp [G, G0, ev] at ha hb <;>
      (try (obtain ⟨rfl, rfl, rfl, rfl⟩ := ha)) <;> (try (obtain ⟨-, rfl, rfl, rfl⟩ := hb)) <;>
      simp_all [G, G0, rk]
  · rcases hd with ⟨⟨i, h, -⟩, -⟩ | ⟨l, hrf⟩
    · rw [Decided.unitOf_none no_unit] at h; cases h
    rcases hrf with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp [rk]
  · rw [Decided.unitOf_none no_unit] at hu; cases hu
  · obtain ⟨i, j, a, b, ⟨hx, -⟩, -⟩ := hp
    rw [Decided.unitOf_none no_unit] at hx; cases hx
  · rcases hrf with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
      rcases in_cases w' l hl' with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp_all [rk]
  · obtain ⟨l, ha', hb'⟩ := hov
    rcases in_cases a l ha' with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rcases in_cases b l hb' with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp_all [rk]
    all_goals simp [Exec.IsInit, G, G0, ev] at hi
  · rcases hrf with ⟨rfl, rfl, hl⟩ | ⟨rfl, rfl, hl⟩
    · refine ⟨by simp [Exec.Writes, Exec.acc?, G, G0, ev], by simp [Exec.Reads, Exec.acc?, G, G0, ev, Op.reads],
        by simp [Exec.In, Exec.fp, G, G0, ev], ?_⟩
      simpa [Exec.In, Exec.fp, Ev.fp, G, G0, ev, el] using hl
    · refine ⟨by simp [Exec.Writes, Exec.acc?, G, G0, ev, Op.writes], by simp [Exec.Reads, Exec.acc?, G, G0, ev,
        Op.reads], ?_, ?_⟩ <;> simpa [Exec.In, Exec.fp, Ev.fp, G, G0, ev, el] using hl
  · rcases reads_only r hr with rfl | rfl
    · exact ⟨_, .inl ⟨rfl, rfl, by simpa [Exec.In, Exec.fp, Ev.fp, G, G0, ev, el] using hl⟩⟩
    · exact ⟨_, .inr ⟨rfl, rfl, by simpa [Exec.In, Exec.fp, Ev.fp, G, G0, ev, el] using hl⟩⟩
  · rcases h1 with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> rcases h2 with ⟨h, rfl, -⟩ | ⟨h, rfl, -⟩ <;> simp_all
  · have hobj : ∀ w l, G.rf w l r → (G.wv w).obj = false := fun w l hrf => by
      rcases hrf with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp [Exec.wv, G, G0, ev, Val.obj, Exec.acc?]
    right
    rcases reads_only r hr with rfl | rfl
    · refine ⟨⟨_, rfl, by simp [Exec.fp, Ev.fp, G, G0, ev, el, el0, Space.bits]⟩, fun w l hrf => ⟨hobj _ _ hrf, fun i j x hi' hj hx => ?_⟩⟩
      rcases hrf with ⟨-, rfl, -⟩ | ⟨h, -, -⟩
      · have hj0 : j = 0 := by
          rcases j with _ | j
          · rfl
          · simp [Exec.fp, G, G0, ev] at hj
        subst hj0
        simp [Exec.wv, G, G0, ev, Val.part, bits, Exec.acc?] at hx
        simp [Exec.rv, G, G0, ev, Op.rv?, Val.part, bits, ← hx, Exec.acc?]
      · simp at h
    · refine ⟨⟨_, rfl, by simp [Exec.fp, Ev.fp, G, G0, ev, el, el1, Space.bits]⟩, fun w l hrf => ⟨hobj _ _ hrf, fun i j x hi' hj hx => ?_⟩⟩
      rcases hrf with ⟨h, -, -⟩ | ⟨-, rfl, -⟩
      · simp at h
      · have hi'' : el1[i]? = some l := by simpa [Exec.fp, Ev.fp, G, G0, ev, el] using hi'
        have hj' : el1[j]? = some l := by simpa [Exec.fp, Ev.fp, G, G0, ev, el] using hj
        obtain rfl := el1_idx hi'' hj'
        simpa [Exec.wv, Exec.rv, G, G0, ev, Op.rv?, Exec.acc?] using hx
  · have h := no_blocks r; rw [Exec.blocks, Option.mem_def.1 ha] at h; simp_all

theorem admitted : G.Admitted := ranked.admitted

/-- **`tear-two-u32-stores-v2-u32-load-global` is allowed**: a complete run of its threads, meeting no warp instance,
has an admitted execution, in which the vector load's element 0 reads 0 and element 1 reads 1 (`%r2 = 0`,
`%r3 = 1`). -/
theorem allowed : ∃ runs, P.Complete runs ∧ P.Met runs ∧
    (∃ (E : Type) (G : Exec (ids (Fin 2) (Fin 2) (Fin 2) Loc) E), P.Executes runs G ∧ G.Admitted) ∧
    ∃ s, Run (P.env 1) (P.env 1).start (runs 1) s ∧ Exited (P.env 1) s ∧ s.regs 2 = some 0 ∧ s.regs 3 = some 1 :=
  ⟨runs, complete, met, ⟨Node, G, executes, admitted⟩, run1⟩


end Lachesis.Allowed.TearTwo

#print axioms Lachesis.Allowed.TearTwo.valid_of_step
#print axioms Lachesis.Allowed.TearTwo.run1
#print axioms Lachesis.Allowed.TearTwo.run0
#print axioms Lachesis.Allowed.TearTwo.complete
#print axioms Lachesis.Allowed.TearTwo.met
#print axioms Lachesis.Allowed.TearTwo.name_inj
#print axioms Lachesis.Allowed.TearTwo.runs_no_unit
#print axioms Lachesis.Allowed.TearTwo.covers
#print axioms Lachesis.Allowed.TearTwo.ev_name
#print axioms Lachesis.Allowed.TearTwo.executes
#print axioms Lachesis.Allowed.TearTwo.no_unit
#print axioms Lachesis.Allowed.TearTwo.no_blocks
#print axioms Lachesis.Allowed.TearTwo.in_cases
#print axioms Lachesis.Allowed.TearTwo.reads_only
#print axioms Lachesis.Allowed.TearTwo.not_init_ld
#print axioms Lachesis.Allowed.TearTwo.el1_idx
#print axioms Lachesis.Allowed.TearTwo.ranked
#print axioms Lachesis.Allowed.TearTwo.admitted
#print axioms Lachesis.Allowed.TearTwo.allowed
