import Proofs.Kit.Warp.Uniform
import Proofs.Kit.Step

/-!
# What one step gives, for the two-lane induction

`StepFacts`, read off every arm of `Instr.step` (`stepFacts`): a step's meetings are its line's, at the lane's count
(`Env.meet`), offering the line and, where the line compares operands (`checkedI`), the operand `argOf` names; and a
step that does not fault counts one meeting exactly where the guard holds at a meeting line, writes no register
`Instr.dsts` omits, and goes where `nextPc` says. `Lanes.lean` uses nothing else of the step. And a step faults only
at a meeting whose instance fails `MeetOk`, `ArgOk` where checked or `Env.matrixOk`, or misses the lane a `shfl` or
`mma.sync` reads (`step_fault`, for `no_fault`).
-/

namespace Lachesis.Warp

open Lachesis Lachesis.Front

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {L : Type} [DecidableEq L]

/-! ## What a step gives -/

/-- Line `(g, i)`'s next line after a step that does not fault, from the guard's value and, for `brx`, its index:
the branch target, the code's end after `exit`, else the next line; none for `trap` (no step). -/
def nextPc (env : Env Reg L) (s : TState Reg) (g : Guard Reg) (i : Instr Reg) : Option Nat :=
  match g.eval env s, i with
  | some true, .bra t => some t
  | some true, .brx idx ts => (s.val env (.reg idx)).bind fun v => ts[v % 2 ^ 32]?
  | some true, .exit => some env.code.length
  | some true, .trap => none
  | some _, _ => some (s.pc + 1)
  | none, _ => none

/-- The instructions whose meeting compares an operand across the warp (`ArgOk`). -/
def checkedI : Instr Reg → Bool
  | .bar .. | .alloc .. | .dealloc .. | .relinquish | .tcLd .. | .tcSt .. | .shfl .. | .cpFenceProxy .. => true
  | _ => false

/-- The operand a meeting offers (`ArgOk`'s `x`, also shuffle data): a CTA barrier's id, an allocator instruction's column
count paired with its address (0 for `relinquish`), a `tcgen05.ld`'s or `st`'s address. -/
def argOf (env : Env Reg L) (s : TState Reg) : Instr Reg → Option Nat
  | .bar b _ _ => (s.barId env b).map (·.val)
  | .alloc t n | .dealloc t n => do
    let t ← s.val env t
    let n ← s.val env n
    pure (Nat.pair n t)
  | .relinquish => some 0
  | .shfl _ _ _ a .. => (s.val env a).map (· % 2 ^ 32)
  | .tcLd _ _ _ t o _ | .tcSt _ _ t o _ _ => (s.val env t).map fun v => (v + o) % 2 ^ 32
  | .cpFenceProxy d a => do pure (cat 64 (← s.val env d) (← s.val env a))
  | _ => none

/-- A record's meeting `.meet l o ins`. -/
def MeetR (r : StepOut L) (l : L) (o : Offer) (ins : Offers) : Prop :=
  ∃ k j : Nat, (r.own[k]?).bind (·[j]?) = some (Ev.meet l o ins)

def isElect : Instr Reg → Bool
  | .elect .. => true
  | _ => false

/-- **What a step of line `(g, i)` from `s` gives**: its meetings are at the lane's count, offering the line and, where
the line is checked, `argOf`'s operand; where it does not fault, it counts one meeting exactly where the guard holds
at a meeting line, writes only `Instr.dsts`'s registers, and goes to `nextPc`. -/
structure StepFacts (env : Env Reg L) (s : TState Reg) (g : Guard Reg) (i : Instr Reg) (r : StepOut L)
    (s' : TState Reg) : Prop where
  meet : ∀ l o ins, MeetR r l o ins → i.mask.isSome ∧ g.eval env s = some true ∧ l = env.meet s.meets ∧
    o.site = s.pc ∧ (checkedI i = true → argOf env s i = some o.arg)
  meets : s'.fault = false → s'.meets = s.meets + if g.eval env s = some true ∧ i.mask.isSome then 1 else 0
  regs : s'.fault = false → ∀ x, x ∉ Instr.dsts i → s'.regs x = s.regs x
  pc : s'.fault = false → nextPc env s g i = some s'.pc
  elected : s'.fault = false → (g.eval env s ≠ some true ∨ isElect i = false) → s'.elected = s.elected
  fires : g.eval env s = some true → i.mask.isSome → ∃ o ins, MeetR r (env.meet s.meets) o ins

variable {env : Env Reg L} {s s' : TState Reg} {r : StepOut L} {g : Guard Reg} {i : Instr Reg}

/-- A record's meeting stays one where own stages come before it. -/
theorem MeetR.prefix {l : L} {o : Offer} {ins : Offers} {pre : List (List (Ev L))} {u : List (List (Access L Nat .unit))}
    (h : MeetR r l o ins) : MeetR ⟨pre ++ r.own, u⟩ l o ins := by
  obtain ⟨k, j, h⟩ := h
  exact ⟨pre.length + k, j, by rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact h⟩

/-- A record's meeting lies in one of its stages. -/
theorem MeetR.mem {l : L} {o : Offer} {ins : Offers} (h : MeetR r l o ins) : ∃ st ∈ r.own, Ev.meet l o ins ∈ st := by
  obtain ⟨k, j, h⟩ := h
  cases hk : r.own[k]? with
  | none => simp [hk] at h
  | some st => exact ⟨st, List.mem_of_getElem? hk, List.mem_of_getElem? (by simpa [hk] using h)⟩

/-- A register write keeps the pc and the meetings, and changes its register alone. -/
@[simp] theorem set_pc (t : TState Reg) (d : Reg) (v : Nat) : (t.set d v).pc = t.pc := rfl
@[simp] theorem set_meets (t : TState Reg) (d : Reg) (v : Nat) : (t.set d v).meets = t.meets := rfl
@[simp] theorem set_elected (t : TState Reg) (d : Reg) (v : Nat) : (t.set d v).elected = t.elected := rfl
@[simp] theorem set_fault (t : TState Reg) (d : Reg) (v : Nat) : (t.set d v).fault = t.fault := rfl
@[simp] theorem set_regs (t : TState Reg) (d y : Reg) (v : Nat) :
    (t.set d v).regs y = if y = d then some v else t.regs y := rfl

/-- A fold of register writes keeps the pc, the meetings (`foldl_set_meets`) and the registers outside `W`
(`foldl_set_regs`). -/
@[simp] theorem foldl_set_pc {α : Type} (f : α → Reg) (v : α → Nat) :
    ∀ (l : List α) (t : TState Reg), (l.foldl (fun t a => t.set (f a) (v a)) t).pc = t.pc
  | [], _ => rfl
  | _ :: l, t => (foldl_set_pc f v l _).trans rfl

@[simp] theorem foldl_set_meets {α : Type} (f : α → Reg) (v : α → Nat) :
    ∀ (l : List α) (t : TState Reg), (l.foldl (fun t a => t.set (f a) (v a)) t).meets = t.meets
  | [], _ => rfl
  | _ :: l, t => (foldl_set_meets f v l _).trans rfl

@[simp] theorem foldl_set_elected {α : Type} (f : α → Reg) (v : α → Nat) :
    ∀ (l : List α) (t : TState Reg), (l.foldl (fun t a => t.set (f a) (v a)) t).elected = t.elected
  | [], _ => rfl
  | _ :: l, t => (foldl_set_elected f v l _).trans rfl

@[simp] theorem foldl_set_fault {α : Type} (f : α → Reg) (v : α → Nat) :
    ∀ (l : List α) (t : TState Reg), (l.foldl (fun t a => t.set (f a) (v a)) t).fault = t.fault
  | [], _ => rfl
  | _ :: l, t => (foldl_set_fault f v l _).trans rfl

theorem foldl_set_regs {α : Type} {W : List Reg} (f : α → Reg) (v : α → Nat) {y : Reg} (hy : y ∉ W) :
    ∀ {l : List α}, (∀ a ∈ l, f a ∈ W) → ∀ t : TState Reg, (l.foldl (fun t a => t.set (f a) (v a)) t).regs y = t.regs y
  | [], _, _ => rfl
  | a :: l, hW, t => by
    rw [List.foldl_cons, foldl_set_regs f v hy (fun b hb => hW b (by simp [hb])), set_regs]
    simp [show y ≠ f a by rintro rfl; exact hy (hW a (by simp))]

/-- A loop body keeps the pc, the meetings, the fault and the registers it does not write. -/
theorem runBody_keeps : ∀ {body : LoopBody Reg} {t t' : TState Reg}, runBody (TState.val env) t body = some t' →
    t'.pc = t.pc ∧ t'.meets = t.meets ∧ t'.fault = t.fault ∧ t'.elected = t.elected ∧ ∀ y ∉ body.map (·.2.1), t'.regs y = t.regs y
  | [], _, _, h => by simp [runBody] at h; simp [h]
  | (o, d, srcs) :: b, t, t', h => by
    simp only [runBody, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, h⟩ := h
    have := runBody_keeps h
    simp only [TState.set, List.map_cons, List.mem_cons, not_or] at this ⊢
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, fun y hy => by simp [this.2.2.2.2 y hy.2, hy.1]⟩

/-- **A step meeting nothing** gives its facts where its record holds no meeting and its state keeps the meetings and
the registers `Instr.dsts` omits and goes where `nextPc` says. -/
theorem plain_facts (hg : g.eval env s = some true) (hm : i.mask = none)
    (hr : ∀ st ∈ r.own, ∀ l o ins, Ev.meet l o ins ∉ st) (hmeets : s'.meets = s.meets)
    (hregs : ∀ y ∉ Instr.dsts i, s'.regs y = s.regs y) (hpc : nextPc env s g i = some s'.pc) (he : s'.elected = s.elected) :
    StepFacts env s g i r s' :=
  ⟨fun l o ins h => let ⟨st, hst, he⟩ := h.mem; (hr st hst l o ins he).elim, fun _ => by simp [hmeets, hm],
    fun _ => hregs, fun _ => hpc, fun _ _ => he, by simp [hm]⟩

/-- **Stages before a step's own** that hold no meeting keep its facts (`tensormap.cp_fenceproxy`'s copy). -/
theorem StepFacts.prefix {pre : List (List (Ev L))} {u : List (List (Access L Nat .unit))}
    (hpre : ∀ st ∈ pre, ∀ l o ins, Ev.meet l o ins ∉ st) (f : StepFacts env s g i r s') :
    StepFacts env s g i ⟨pre ++ r.own, u⟩ s' := by
  refine ⟨fun l o ins h => ?_, f.meets, f.regs, f.pc, f.elected, fun hg hm => ?_⟩
  · obtain ⟨st, hst, he⟩ := h.mem
    rcases List.mem_append.1 hst with hst | hst
    · exact (hpre st hst l o ins he).elim
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hst
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 he
    exact f.meet l o ins ⟨k, j, by simp [hk, hj]⟩
  · obtain ⟨o, ins, h⟩ := f.fires hg hm
    exact ⟨o, ins, h.prefix⟩

/-- **A rendezvous step** gives its facts where its own stages `rest` hold no meeting, its offer is `argOf`'s where
the line is checked, and its continuation keeps the pc, the meetings and the registers `Instr.dsts` omits. -/
theorem meetStep_facts {x : Nat} {ord ok : Bool} {mt : Meet} {rest : List (List (Ev L))} {os : Option (TState Reg)}
    (hg : g.eval env s = some true) (hpc : nextPc env s g i = some (s.pc + 1))
    (hx : checkedI i = true → argOf env s i = some x) (hrest : ∀ st ∈ rest, ∀ l o ins, Ev.meet l o ins ∉ st)
    (hs0 : ∀ s0 ∈ os, s0.pc = s.pc ∧ s0.meets = s.meets ∧ (isElect i = false → s0.elected = s.elected) ∧
      ∀ y ∉ Instr.dsts i, s0.regs y = s.regs y)
    (h : meetStep env s i x ord mt rest os ok = some (r, s')) : StepFacts env s g i r s' := by
  simp only [meetStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨m, hm, _, -, _, -, h⟩ := h
  have hmeet : ∀ st, st = [meetEv env s x mt.1] ∨ st ∈ syncEvs env s x ord mt ++ rest → ∀ l o ins,
      Ev.meet l o ins ∈ st → i.mask.isSome ∧ g.eval env s = some true ∧ l = env.meet s.meets ∧ o.site = s.pc ∧
        (checkedI i = true → argOf env s i = some o.arg) := by
    intro st hst l o ins he
    simp only [syncEvs, meetEv, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | (rfl | rfl) | hst
    any_goals simp only [List.mem_cons, List.not_mem_nil, or_false, Ev.meet.injEq, reduceCtorEq] at he
    any_goals obtain ⟨rfl, rfl, rfl⟩ := he; exact ⟨by simp [hm], hg, rfl, rfl, hx⟩
    exact (hrest st hst l o ins he).elim
  rcases os with _ | s0 <;> split at h <;> cases h <;>
    refine ⟨fun l o ins h => let ⟨st, hst, he⟩ := h.mem; hmeet st (by simp_all) l o ins he, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp_all [TState.adv]
  all_goals exact ⟨_, _, 0, 0, rfl⟩

/-- **A `tcgen05.ld`'s or `st`'s step** gives its facts as its rendezvous does. -/
theorem tcIssue_facts {x : Nat} {mt : Meet} {c : AsyncOp} {u : List (Access L Nat .unit)} {s0 : TState Reg}
    (hg : g.eval env s = some true) (hpc : nextPc env s g i = some (s.pc + 1))
    (hx : checkedI i = true → argOf env s i = some x)
    (hs0 : s0.pc = s.pc ∧ s0.meets = s.meets ∧ (isElect i = false → s0.elected = s.elected) ∧
      ∀ y ∉ Instr.dsts i, s0.regs y = s.regs y)
    (h : tcIssue env s i x mt c u s0 = some (r, s')) : StepFacts env s g i r s' := by
  simp only [tcIssue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨⟨r0, s1⟩, hm, h⟩ := h
  cases h
  have f := meetStep_facts hg hpc hx (by simp) (by simpa using hs0) hm
  refine ⟨fun l o ins ⟨k, j, h⟩ => ?_, f.meets, f.regs, f.pc, f.elected, ?_⟩
  · cases k with
    | zero => cases j <;> simp at h
    | succ k => exact f.meet l o ins ⟨k, j, h⟩
  · intro hg' hm'
    obtain ⟨o, ins, k, j, h⟩ := f.fires hg' hm'
    exact ⟨o, ins, k + 1, j, h⟩

/-- **An allocator step** gives its facts where the performing lane's stages hold no meeting. -/
theorem tcStep_facts {x : Nat} {mt : Meet} {rest : Unit → Option (List (List (Ev L)))} {after : List (List (Ev L))}
    (hg : g.eval env s = some true) (hpc : nextPc env s g i = some (s.pc + 1))
    (hx : checkedI i = true → argOf env s i = some x)
    (hrest : ∀ rs, rest () = some rs → ∀ st ∈ rs, ∀ l o ins, Ev.meet l o ins ∉ st)
    (hafter : ∀ st ∈ after, ∀ l o ins, Ev.meet l o ins ∉ st)
    (h : tcStep env s i x mt rest after = some (r, s')) : StepFacts env s g i r s' := by
  unfold tcStep at h
  by_cases hl : env.leads = true
  · simp only [hl, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rs, hrs, h⟩ := h
    exact meetStep_facts hg hpc hx (fun st hst => (List.mem_append.1 hst).elim (hrest rs hrs st) (hafter st))
      (by simp) h
  · simp only [hl, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, List.nil_append] at h
    exact meetStep_facts hg hpc hx hafter (by simp) h

set_option maxHeartbeats 6000000 in
/-- **An instruction's step gives its facts** where the guard holds, arm by arm. -/
theorem instr_facts {c : Choice i} (hg : g.eval env s = some true) (h : Instr.step env s i c = some (r, s')) :
    StepFacts env s g i r s' := by
  cases i
  case trap => simp [Instr.step] at h
  case cpFenceProxy =>
    obtain ⟨mt, v, n⟩ := c
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨d, hd, a, ha, ⟨r0, s0⟩, hm, h⟩ := h
    have f := meetStep_facts hg (by simp [nextPc, hg]) (fun _ => by simp [argOf, hd, ha]) (by simp) (by simp) hm
    split at h <;> simp [Option.bind_eq_some_iff] at h <;> (try cases_type* Exists And) <;> subst_vars
    exacts [StepFacts.prefix (pre := [_, _, _]) (by simp) f, StepFacts.prefix (pre := [_]) (by simp) f]
  case mmaSync =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine meetStep_facts hg (by simp [nextPc, hg]) (by simp [checkedI]) ?_ (fun s0 h0 => ?_) ‹_›
    · simp
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h0
    exact ⟨foldl_set_pc .., foldl_set_meets .., fun _ => foldl_set_elected .., fun y hy => foldl_set_regs _ _ hy (fun a ha => (List.of_mem_zip ha).1) _⟩
  case' clcQuery fld => cases fld
  case' bar f => cases f
  all_goals
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    try cases_type* And Exists
    (try split_ifs at *) <;> (try simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at *) <;>
      (try cases_type* And Exists) <;> (try subst_vars)
  all_goals first
    | refine meetStep_facts hg ?_ ?_ ?_ ?_ ‹_›
    | refine tcIssue_facts hg ?_ ?_ ?_ ‹_›
    | refine tcStep_facts hg ?_ ?_ ?_ ?_ ‹_›
    | refine plain_facts hg rfl ?_ ?_ ?_ ?_ ?_
  all_goals try rfl
  all_goals (try split) <;> (try have := runBody_keeps (env := env) (by assumption)) <;>
    try simp_all (config := { contextual := true }) [nextPc, checkedI, isElect, argOf, barEvs, Instr.dsts, TState.adv, iter,
      Env.peerWait, Option.bind_eq_some_iff, or_imp, forall_and]
  all_goals try (intros; rename_i y hy; exact foldl_set_regs _ _ hy (fun a ha => by
    first | exact (List.of_mem_zip ha).1 | exact List.fst_mem_of_mem_zipIdx ha) _)
  all_goals aesop

/-- **Every valid step gives its facts**, arm by arm. -/
theorem stepFacts {env : Env Reg L} {s s' : TState Reg} {r : StepOut L} (h : Valid env s r s') :
    s.fault = false ∧ ∃ g i, env.code[s.pc]? = some (g, i) ∧ StepFacts env s g i r s' := by
  unfold Valid at h
  split at h
  next g i hc =>
    obtain ⟨c, hs⟩ := h
    refine ⟨by simp_all [step, Option.bind_eq_some_iff], g, i, hc, ?_⟩
    rcases post_of_step ⟨c, hs⟩ with ⟨hg, c, h⟩ | ⟨hg, rfl, rfl⟩
    · exact instr_facts hg h
    · exact ⟨by simp [MeetR], by simp [hg, TState.adv], by simp [TState.adv], by simp [nextPc, hg, TState.adv], by simp [TState.adv], by simp [hg]⟩
  next => exact h.elim

/-! ## Where a step faults -/

/-- Instructions that can fault on a missing lane after the rendezvous wait. -/
def needsLane : Instr Reg → Bool
  | .shfl .. | .mmaSync .. => true
  | _ => false

def Failed (env : Env Reg L) (s : TState Reg) (i : Instr Reg) (r : StepOut L) (x : Nat) (ins : Offers) : Prop :=
  MeetOk s ins = false ∨ (checkedI i = true ∧ ArgOk x ins = false) ∨
    (∃ tr ds a, i = .ldmatrix tr ds a) ∨ (∃ k tr a xs, i = .stmatrix k tr a xs) ∨
    ((needsLane i ∧ ∃ q, ins q = none) ∧ ∃ (k j : Nat) (sem : _) (v : Val), (r.own[k]?).bind (·[j]?) =
      some (Ev.acc ⟨[env.meet s.meets], .read sem (.wait (.reached env.peers)) v⟩))

/-- A failed meeting stays failed where own stages come before the record's. -/
theorem Failed.prefix {x : Nat} {ins : Offers} {pre : List (List (Ev L))} {u : List (List (Access L Nat .unit))}
    (h : Failed env s i r x ins) : Failed env s i ⟨pre ++ r.own, u⟩ x ins := by
  rcases h with h | h | h | h | ⟨hq, k, j, sem, v, h⟩
  exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl h))),
    .inr (.inr (.inr (.inr ⟨hq, pre.length + k, j, sem, v, by
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact h⟩)))]

/-- **A rendezvous step that faults** failed its meeting's checks (`MeetOk`, or its own `ok`: `ArgOk` where the line is
checked, `Env.matrixOk` at `ldmatrix` and `stmatrix`), or its continuation is none, where a lane offers nothing
(`hnone`) and the record holds the rendezvous wait. -/
theorem meetStep_fault {x : Nat} {ord ok : Bool} {mt : Meet} {rest : List (List (Ev L))} {os : Option (TState Reg)}
    (hx : checkedI i = true → argOf env s i = some x)
    (hok : ok = true ∨ (checkedI i = true ∧ ok = ArgOk x mt.1) ∨ (∃ tr ds a, i = .ldmatrix tr ds a) ∨
      ∃ k tr a xs, i = .stmatrix k tr a xs)
    (hos : ∀ s0 ∈ os, s0.fault = false)
    (hnone : os = none → (needsLane i ∧ ∃ q, mt.1 q = none) ∨ (∃ tr ds a, i = .ldmatrix tr ds a) ∨ ∃ k tr a xs, i = .stmatrix k tr a xs)
    (hf : s'.fault = true) (h : meetStep env s i x ord mt rest os ok = some (r, s')) :
    s' = {s with fault := true} ∧ ∃ x ins, i.mask.isSome = true ∧ MeetR r (env.meet s.meets) ⟨s.pc, x⟩ ins ∧
      (checkedI i = true → argOf env s i = some x) ∧
      Failed env s i r x ins := by
  simp only [meetStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨m, hm, _, -, _, -, h⟩ := h
  refine ⟨?_, x, mt.1, by simp [hm], ?_⟩
  · rcases os with _ | s0 <;> split at h <;> cases h <;> simp_all [TState.adv]
  rcases os with _ | s0 <;> split at h <;> rename_i hc <;> cases h <;> refine ⟨⟨0, 0, rfl⟩, hx, ?_⟩
  all_goals unfold Failed
  · rcases hnone rfl with hq | hq | hq
    exacts [.inr (.inr (.inr (.inr ⟨hq, 1, 0, _, _, rfl⟩))), .inr (.inr (.inl hq)), .inr (.inr (.inr (.inl hq)))]
  all_goals rcases hok with rfl | ⟨hi, rfl⟩ | hl | hl <;> cases hmo : MeetOk s mt.1 <;> simp_all [TState.adv]

/-- **A `tcgen05.ld`'s or `st`'s step that faults** failed its rendezvous' checks. -/
theorem tcIssue_fault {x : Nat} {mt : Meet} {c : AsyncOp} {u : List (Access L Nat .unit)} {s0 : TState Reg}
    (hx : checkedI i = true → argOf env s i = some x) (hs0 : s0.fault = false) (hc : checkedI i = true)
    (hf : s'.fault = true) (h : tcIssue env s i x mt c u s0 = some (r, s')) :
    s' = {s with fault := true} ∧ ∃ x ins, i.mask.isSome = true ∧ MeetR r (env.meet s.meets) ⟨s.pc, x⟩ ins ∧
      (checkedI i = true → argOf env s i = some x) ∧
      Failed env s i r x ins := by
  simp only [tcIssue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨⟨r0, s1⟩, hm, h⟩ := h
  cases h
  obtain ⟨hk, x, ins, h1, ⟨k, j, h2⟩, h3, h4⟩ :=
    meetStep_fault hx (.inr (.inl ⟨hc, rfl⟩)) (by simpa using hs0) (by simp) hf hm
  refine ⟨hk, x, ins, h1, ⟨k + 1, j, h2⟩, h3, ?_⟩
  rcases h4 with h4 | h4 | h4 | h4 | ⟨hq, k, j, sem, v, he⟩
  exacts [.inl h4, .inr (.inl h4), .inr (.inr (.inl h4)), .inr (.inr (.inr (.inl h4))),
    .inr (.inr (.inr (.inr ⟨hq, k + 1, j, sem, v, he⟩)))]

/-- **An allocator step that faults** failed its rendezvous' checks. -/
theorem tcStep_fault {x : Nat} {mt : Meet} {rest : Unit → Option (List (List (Ev L)))} {after : List (List (Ev L))}
    (hx : checkedI i = true → argOf env s i = some x) (hs : s.fault = false) (hc : checkedI i = true)
    (hf : s'.fault = true) (h : tcStep env s i x mt rest after = some (r, s')) :
    s' = {s with fault := true} ∧ ∃ x ins, i.mask.isSome = true ∧ MeetR r (env.meet s.meets) ⟨s.pc, x⟩ ins ∧
      (checkedI i = true → argOf env s i = some x) ∧
      Failed env s i r x ins := by
  unfold tcStep at h
  by_cases hl : env.leads = true
  · simp only [hl, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rs, -, h⟩ := h
    exact meetStep_fault hx (.inr (.inl ⟨hc, rfl⟩)) (by simpa using hs) (by simp) hf h
  · simp only [hl, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_some] at h
    exact meetStep_fault hx (.inr (.inl ⟨hc, rfl⟩)) (by simpa using hs) (by simp) hf h

/-- A register an `mma.sync` reads lies at a lane of the warp: row or column `g < 8`, register `t mod 4n` along K, n halves
a register (`mmaSyncOuts`). -/
theorem frag_lt {g n : Nat} (t : Nat) (hg : g < 8) (hn : 0 < n) : 4 * g + t % (4 * n) / n < 32 := by
  have : t % (4 * n) / n < 4 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ (by omega))
  omega

/-- A map whose every result is some has its results. -/
theorem mapM_isSome {α β : Type} {f : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → (l.mapM f).isSome
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a (by simp))
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 (mapM_isSome (l := l) fun x hx => h x (by simp [hx]))
    simp [List.mapM_cons, hb, hbs]

/-- A bind of results that are some is some. -/
theorem bind_isSome {α β : Type} {x : Option α} {f : α → Option β} (hx : x.isSome) (hf : ∀ a, (f a).isSome) :
    (x >>= f).isSome := by
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 hx; exact hf a

/-- An `mma.sync`'s outputs are none only where a lane that supplies one offers nothing (`mmaSyncOuts`: each register
lies at one lane, `frag_lt`). -/
theorem mmaSyncOuts_none {m : Nat} {x : Numerics.Key}
    {f : (a b : { xs : List Nat // xs.length = x.k }) → Nat → Option Nat} {cs : List Nat} {ins : Offers}
    (h : mmaSyncOuts env m x f cs ins = none) : ∃ q, ins q = none := by
  by_contra hq
  simp only [not_exists, ← ne_eq, Option.ne_none_iff_isSome] at hq
  rw [← Option.not_isSome_iff_eq_none] at h
  refine h (mapM_isSome fun ⟨⟨t, hh⟩, j⟩ _ => ?_)
  have hc : (matrixCoord env.lane 2 false t hh).2 / 2 < 8 := by simp [matrixCoord]; omega
  have hn : 0 < max 32 x.a.bits / 16 := by omega
  dsimp only
  generalize matrixCoord env.lane 2 false t hh = mc at hc ⊢
  refine bind_isSome (bind_isSome (mapM_isSome fun k _ => ?_) fun _ => rfl) fun _ =>
    bind_isSome (bind_isSome (mapM_isSome fun k _ => ?_) fun _ => rfl) fun _ => rfl
  · rw [dif_pos (frag_lt _ (Nat.mod_lt _ (by omega)) hn)]
    exact bind_isSome (hq _) fun _ => rfl
  · rw [dif_pos (frag_lt _ hc hn)]
    exact bind_isSome (hq _) fun _ => rfl

set_option maxHeartbeats 1000000 in
/-- **An instruction's step that faults** is a rendezvous that failed its checks, arm by arm, and sets only the fault bit. -/
theorem instr_fault {c : Choice i} (hs : s.fault = false) (h : Instr.step env s i c = some (r, s'))
    (hf : s'.fault = true) :
    s' = {s with fault := true} ∧ ∃ x ins, i.mask.isSome = true ∧ MeetR r (env.meet s.meets) ⟨s.pc, x⟩ ins ∧
      (checkedI i = true → argOf env s i = some x) ∧
      Failed env s i r x ins := by
  cases i
  case trap => simp [Instr.step] at h
  case cpFenceProxy =>
    obtain ⟨mt, v, n⟩ := c
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨d, hd, a, ha, ⟨r0, s0⟩, hm, h⟩ := h
    split at h <;> simp [Option.bind_eq_some_iff] at h <;> (try cases_type* Exists And) <;> subst_vars
    all_goals
      obtain ⟨h1, x, ins, h2, h3, h4, h5⟩ := meetStep_fault (fun _ => by simp [argOf, hd, ha])
        (.inr (.inl ⟨rfl, rfl⟩)) (by simp [hs]) (by simp) hf hm
    exacts [⟨h1, x, ins, h2, h3.prefix (pre := [_, _, _]), h4, h5.prefix (pre := [_, _, _])⟩,
      ⟨h1, x, ins, h2, h3.prefix (pre := [_]), h4, h5.prefix (pre := [_])⟩]
  case mmaSync =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine meetStep_fault (by simp [checkedI]) (.inl rfl) ?_ ?_ hf ‹_›
    · simp [hs]
    · exact fun h0 => .inl ⟨rfl,mmaSyncOuts_none (Option.map_eq_none_iff.1 h0)⟩
  case' clcQuery fld => cases fld
  case' bar f => cases f
  all_goals
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    try cases_type* And Exists
    try subst_vars
  all_goals first
    | refine meetStep_fault ?_ ?_ ?_ ?_ hf ‹_›
    | refine tcIssue_fault ?_ ?_ rfl hf ‹_›
    | refine tcStep_fault ?_ hs rfl hf ‹_›
    | exfalso
  all_goals (try split_ifs at *) <;> (try split) <;> (try have := runBody_keeps (env := env) (by assumption)) <;>
    try simp_all [checkedI, argOf, needsLane, TState.adv, iter, Option.bind_eq_some_iff]
  all_goals aesop

/-- **A step faults only at a failed meeting** (`Step.meetStep`, arm by arm): the faulting step's line is a meeting,
its record holds the meeting, with `argOf`'s offer where the line is checked, and the instance fails `MeetOk`, or `ArgOk`
where the line is checked, or the line is `ldmatrix` or `stmatrix` (`Env.matrixOk`), or a lane offers nothing where the
record holds the rendezvous wait (a `shfl`'s or `mma.sync`'s supplier, D-SH). -/
theorem step_fault {env : Env Reg L} {s s' : TState Reg} {r : StepOut L} (hv : Valid env s r s')
    (hf : s'.fault = true) :
    ∃ g i x ins, env.code[s.pc]? = some (g, i) ∧ i.mask.isSome = true ∧
      MeetR r (env.meet s.meets) ⟨s.pc, x⟩ ins ∧ (checkedI i = true → argOf env s i = some x) ∧
      Failed env s i r x ins := by
  unfold Valid at hv
  split at hv
  next g i hc =>
    obtain ⟨c, hs⟩ := hv
    have h0 : s.fault = false := by simp_all [step, Option.bind_eq_some_iff]
    rcases post_of_step ⟨c, hs⟩ with ⟨-, c, h⟩ | ⟨-, -, rfl⟩
    · obtain ⟨-, x, ins, h1⟩ := instr_fault h0 h hf
      exact ⟨g, i, x, ins, hc, h1⟩
    · simp_all [TState.adv]
  next => exact hv.elim

/-- A fault leaves the PC and all registers available to the continuation rule. -/
theorem fault_state {env : Env Reg L} {s s' : TState Reg} {r : StepOut L} (hv : Valid env s r s')
    (hf : s'.fault = true) : s' = {s with fault := true} := by
  unfold Valid at hv
  split at hv
  next g i hc =>
    obtain ⟨c, hs⟩ := hv
    have h0 : s.fault = false := by simp_all [step, Option.bind_eq_some_iff]
    rcases post_of_step ⟨c, hs⟩ with ⟨-, c, h⟩ | ⟨-, -, rfl⟩
    · exact (instr_fault h0 h hf).1
    · simp_all [TState.adv]
  next => exact hv.elim

theorem fault_meets {env : Env Reg L} {s s' : TState Reg} {r : StepOut L} (hv : Valid env s r s')
    (hf : s'.fault = true) : s'.meets = s.meets := by rw [fault_state hv hf]

end Lachesis.Warp
