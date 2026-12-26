import Proofs.Kit.Warp.Uniform
import Proofs.Kit.Step

/-!
# What one step gives, for the two-lane induction

`StepFacts`, read off every arm of `Instr.step` (`stepFacts`): a step's meetings are its line's, at the lane's count
(`Env.meet`), offering the line and, where the line compares operands (`checkedI`), the operand `argOf` names; it
counts one meeting exactly where the guard holds at a meeting line, writes no register `Instr.dsts` omits, and, where
its record does not say that the line failed (`StepOut.fails`), goes where `nextPc` says. `Lanes.lean` uses nothing else
of the step.
-/

namespace Lachesis.Warp

open Lachesis Lachesis.Front

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {L : Type} [DecidableEq L]

/-! ## What a step gives -/

/-- Line `(g, i)`'s next line after a step that does not fail, from the guard's value and, for `brx`, its index:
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

/-- **What a step of line `(g, i)` from `s` gives**: its meetings are at the lane's count, under a
membermask that names it, offering the line and, where
the line is checked, `argOf`'s operand; it counts one meeting exactly where the guard holds at a meeting line, a failed
meeting too, and writes only `Instr.dsts`'s registers; where it does not fail, it goes to `nextPc`. -/
structure StepFacts (env : Env Reg L) (s : TState Reg) (g : Guard Reg) (i : Instr Reg) (r : StepOut L)
    (s' : TState Reg) : Prop where
  meet : ∀ l o ins, MeetR r l o ins → i.mask.isSome ∧ g.eval env s = some true ∧ l = env.meet (i.maskAt env s) s.meets ∧
    o.site = s.pc ∧ (checkedI i = true → argOf env s i = some o.arg) ∧ (i.maskAt env s).testBit env.lane
  meets : s'.meets = s.meets + if g.eval env s = some true ∧ i.mask.isSome then 1 else 0
  regs : ∀ x, x ∉ Instr.dsts i → s'.regs x = s.regs x
  pc : r.fails = false → nextPc env s g i = some s'.pc
  fires : g.eval env s = some true → i.mask.isSome → ∃ o ins, MeetR r (env.meet (i.maskAt env s) s.meets) o ins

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

theorem foldl_set_regs {α : Type} {W : List Reg} (f : α → Reg) (v : α → Nat) {y : Reg} (hy : y ∉ W) :
    ∀ {l : List α}, (∀ a ∈ l, f a ∈ W) → ∀ t : TState Reg, (l.foldl (fun t a => t.set (f a) (v a)) t).regs y = t.regs y
  | [], _, _ => rfl
  | a :: l, hW, t => by
    rw [List.foldl_cons, foldl_set_regs f v hy (fun b hb => hW b (by simp [hb])), set_regs]
    simp [show y ≠ f a by rintro rfl; exact hy (hW a (by simp))]

/-- A loop body keeps the pc, the meetings and the registers it does not write. -/
theorem runBody_keeps : ∀ {body : LoopBody Reg} {t t' : TState Reg}, runBody (TState.val env) t body = some t' →
    t'.pc = t.pc ∧ t'.meets = t.meets ∧ ∀ y ∉ body.map (·.2.1), t'.regs y = t.regs y
  | [], _, _, h => by simp [runBody] at h; simp [h]
  | (o, d, srcs) :: b, t, t', h => by
    simp only [runBody, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, h⟩ := h
    have := runBody_keeps h
    simp only [TState.set, List.map_cons, List.mem_cons, not_or] at this ⊢
    exact ⟨this.1, this.2.1, fun y hy => by simp [this.2.2 y hy.2, hy.1]⟩

/-- So does a loop's pass, taken where its body is defined (`iter`), its registers the polled one and the body's. -/
theorem iter_keeps {t : TState Reg} {d : Reg} {body : LoopBody Reg} {x : Nat} :
    ((iter env t d body x).getD t).pc = t.pc ∧ ((iter env t d body x).getD t).meets = t.meets ∧
      ∀ y ∉ d :: body.map (·.2.1), ((iter env t d body x).getD t).regs y = t.regs y := by
  cases h : iter env t d body x with
  | none => simp
  | some u =>
    obtain ⟨h1, h2, h3⟩ := runBody_keeps h
    exact ⟨h1, h2, fun y hy => (h3 y (by simp_all)).trans (by simp_all)⟩

/-- **A step meeting nothing** gives its facts where its record holds no meeting and its state keeps the meetings and
the registers `Instr.dsts` omits and goes where `nextPc` says. -/
theorem plain_facts (hg : g.eval env s = some true) (hm : i.mask = none)
    (hr : ∀ st ∈ r.own, ∀ l o ins, Ev.meet l o ins ∉ st) (hmeets : s'.meets = s.meets)
    (hregs : ∀ y ∉ Instr.dsts i, s'.regs y = s.regs y) (hpc : r.fails = false → nextPc env s g i = some s'.pc) :
    StepFacts env s g i r s' :=
  ⟨fun l o ins h => let ⟨st, hst, he⟩ := h.mem; (hr st hst l o ins he).elim, by simp [hmeets, hm], hregs, hpc, by simp [hm]⟩

/-- **Stages before a step's own** that hold no meeting keep its facts (`tensormap.cp_fenceproxy`'s copy). -/
theorem StepFacts.prefix {pre : List (List (Ev L))} {u : List (List (Access L Nat .unit))}
    (hpre : ∀ st ∈ pre, ∀ l o ins, Ev.meet l o ins ∉ st) (f : StepFacts env s g i r s') :
    StepFacts env s g i ⟨pre ++ r.own, u⟩ s' := by
  refine ⟨fun l o ins h => ?_, f.meets, f.regs, fun h => f.pc ?_, fun hg hm => ?_⟩
  · obtain ⟨st, hst, he⟩ := h.mem
    rcases List.mem_append.1 hst with hst | hst
    · exact (hpre st hst l o ins he).elim
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hst
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 he
    exact f.meet l o ins ⟨k, j, by simp [hk, hj]⟩
  · simp only [StepOut.fails, List.any_append, Bool.or_eq_false_iff] at h ⊢
    exact h.2
  · obtain ⟨o, ins, h⟩ := f.fires hg hm
    exact ⟨o, ins, h.prefix⟩

/-- **A rendezvous step** gives its facts where its own stages `rest` hold no meeting, its offer is `argOf`'s where
the line is checked, and its continuation keeps the pc and the registers `Instr.dsts` omits. -/
theorem meetStep_facts {x : Nat} {ord ok : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev L))} {os : Option (TState Reg)}
    (hg : g.eval env s = some true) (hpc : nextPc env s g i = some (s.pc + 1))
    (hx : checkedI i = true → argOf env s i = some x) (hrest : ∀ st ∈ rest, ∀ l o ins, Ev.meet l o ins ∉ st)
    (hs0 : ∀ s0 ∈ os, s0.pc = s.pc ∧ ∀ y ∉ Instr.dsts i, s0.regs y = s.regs y)
    (h : meetStep env s i x ord told pick rest os ok = some (r, s')) : StepFacts env s g i r s' := by
  have hm : i.mask.isSome := by
    cases hm : i.mask <;> simp_all [meetStep]
  obtain ⟨hn, h, h'⟩ := meetStep_read h
  have hmeet : ∀ st, st = [meetEv env s (i.maskAt env s) x told.ins] ∨ st ∈ syncEvs env s (i.maskAt env s) x ord told ++ rest → ∀ l o ins,
      Ev.meet l o ins ∈ st → i.mask.isSome ∧ g.eval env s = some true ∧ l = env.meet (i.maskAt env s) s.meets ∧ o.site = s.pc ∧
        (checkedI i = true → argOf env s i = some o.arg) ∧ (i.maskAt env s).testBit env.lane := by
    intro st hst l o ins he
    simp only [syncEvs, meetEv, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | (rfl | rfl) | hst
    any_goals simp only [List.mem_cons, List.not_mem_nil, or_false, Ev.meet.injEq, reduceCtorEq] at he
    any_goals obtain ⟨rfl, rfl, rfl⟩ := he; exact ⟨hm, hg, rfl, rfl, hx, hn⟩
    exact (hrest st hst l o ins he).elim
  rcases os with _ | s0 <;> cases hk : (MeetOk s told.ins && ok) <;>
    simp only [hk, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Option.isSome_some] at h h' <;> subst h h' <;>
    refine ⟨fun l o ins h => let ⟨st, hst, he⟩ := h.mem; ?_, ?_, ?_, ?_, fun _ _ => ⟨_, _, 0, 0, rfl⟩⟩
  all_goals first
    | (simp only [Bool.false_eq_true, ↓reduceIte, StepOut.fail, List.mem_append, List.mem_singleton, Option.isSome_none, Option.isSome_some] at hst
       rcases hst with hst | rfl <;> [exact hmeet st (by simp_all) l o ins he; simp at he])
    | exact hmeet st (by simp_all) l o ins he
    | simp_all [TState.adv, TState.past]

/-- **A `tcgen05.ld`'s or `st`'s step** gives its facts as its rendezvous does. -/
theorem tcIssue_facts {x : Nat} {told : Told} {pick : Pick} {c : AsyncOp} {u : List (Access L Nat .unit)} {s0 : TState Reg}
    (hg : g.eval env s = some true) (hpc : nextPc env s g i = some (s.pc + 1))
    (hx : checkedI i = true → argOf env s i = some x)
    (hs0 : s0.pc = s.pc ∧ ∀ y ∉ Instr.dsts i, s0.regs y = s.regs y)
    (h : tcIssue env s i x told pick c u s0 = some (r, s')) : StepFacts env s g i r s' := by
  simp only [tcIssue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨⟨r0, s1⟩, hm, h⟩ := h
  cases h
  have f := meetStep_facts hg hpc hx (by simp) (by simpa using hs0) hm
  refine ⟨fun l o ins ⟨k, j, h⟩ => ?_, f.meets, f.regs, f.pc, ?_⟩
  · cases k with
    | zero => cases j <;> simp at h
    | succ k => exact f.meet l o ins ⟨k, j, h⟩
  · intro hg' hm'
    obtain ⟨o, ins, k, j, h⟩ := f.fires hg' hm'
    exact ⟨o, ins, k + 1, j, h⟩

/-- **An allocator step** gives its facts where the performing lane's stages hold no meeting. -/
theorem tcStep_facts {x : Nat} {told : Told} {pick : Pick} {rest : Unit → Option (List (List (Ev L)))} {after : List (List (Ev L))}
    (hg : g.eval env s = some true) (hpc : nextPc env s g i = some (s.pc + 1))
    (hx : checkedI i = true → argOf env s i = some x)
    (hrest : ∀ rs, rest () = some rs → ∀ st ∈ rs, ∀ l o ins, Ev.meet l o ins ∉ st)
    (hafter : ∀ st ∈ after, ∀ l o ins, Ev.meet l o ins ∉ st)
    (h : tcStep env s i x told pick rest after = some (r, s')) : StepFacts env s g i r s' := by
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
theorem instr_facts {told : Told} {pick : Pick} (hg : g.eval env s = some true) (h : Instr.step env s told pick i = some (r, s')) :
    StepFacts env s g i r s' := by
  cases i
  case trap => simp [Instr.step] at h
  case cpFenceProxy =>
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
    exact ⟨foldl_set_pc .., fun y hy => foldl_set_regs _ _ hy (fun a ha => (List.of_mem_zip ha).1) _⟩
  case cpBulk =>
    obtain ⟨⟨rest, e, hf⟩, rfl⟩ := cpBulk_own h
    refine plain_facts hg rfl (fun st hst l o ins he => ?_) rfl (fun _ _ => rfl) (fun _ => by simp [hg, nextPc, TState.adv])
    rw [e] at hst
    rcases List.mem_cons.1 hst with rfl | hst
    · simp at he
    · simp [hf st hst] at he
  case multimem =>
    replace h := multimem_read h
    obtain ⟨-, ⟨_, rfl, -⟩, h⟩ := h
    refine plain_facts hg rfl (by simp) ?_ (fun y hy => ?_) (fun _ => ?_) <;>
      rcases h with rfl | ⟨_, _, _, _, rfl, rfl⟩ <;> simp_all [Instr.dsts, nextPc, TState.adv, TState.set]
  case spin | casSpin =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    cases_type* And Exists
    subst_vars
    exact plain_facts hg rfl (by simp) (iter_keeps (env := env)).2.1 (iter_keeps (env := env)).2.2
      (fun _ => by simp only [nextPc, hg]; exact congrArg (fun n => some (n + 1)) (iter_keeps (env := env)).1.symm)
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
    | refine plain_facts hg rfl ?_ ?_ ?_ ?_
  all_goals try rfl
  all_goals (try split) <;> (try have := runBody_keeps (env := env) (by assumption)) <;>
    try simp_all (config := { contextual := true }) [nextPc, checkedI, argOf, barEvs, Instr.dsts, TState.adv, StepOut.fail, iter,
      Env.peerWait, Option.bind_eq_some_iff, or_imp, forall_and]
  all_goals try (intros; rename_i y hy; exact foldl_set_regs _ _ hy (fun a ha => by
    first | exact (List.of_mem_zip ha).1 | exact List.fst_mem_of_mem_zipIdx ha) _)
  all_goals aesop

/-- **Every valid step gives its facts**, arm by arm. -/
theorem stepFacts {env : Env Reg L} {s s' : TState Reg} {r : StepOut L} (h : Valid env s r s') :
    ∃ g i, env.code[s.pc]? = some (g, i) ∧ StepFacts env s g i r s' := by
  unfold Valid at h
  split at h
  next g i hc =>
    refine ⟨g, i, hc, ?_⟩
    rcases post_of_step h with ⟨hg, _, _, h⟩ | ⟨hg, rfl, rfl⟩
    · exact instr_facts hg h
    · exact ⟨by simp [MeetR], by simp [hg, TState.adv], by simp [TState.adv], by simp [nextPc, hg, TState.adv], by simp [hg]⟩
  next => exact h.elim

end Lachesis.Warp
