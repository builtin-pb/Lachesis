import Proofs.Kit.Barriers.Continue.Inputs
import Proofs.Kit.Warp.Lanes
import Proofs.Kit.Flow.Return

/-! # A live instruction in the supported domain defines every destination -/

namespace Lachesis.Flow.Barriers.Operands

open Warp

variable {L : Type} {e : Env Nat L} {s s' : State} {r : StepOut L} {i : Instr Nat}
  {d : Nat}

private theorem fold {A : Type} {f : A → Nat} {g : A → Nat} {xs : List A}
    (has : (s.regs d).isSome ∨ d ∈ xs.map f) :
    ((xs.foldl (fun t x => t.set (f x) (g x)) s).regs d).isSome := by
  induction xs generalizing s with
  | nil => simpa using has
  | cons a xs ih =>
    apply ih
    by_cases eq : d = f a
    · left; simp [TState.set,eq]
    simpa [TState.set,eq] using has

private theorem vector {ds : List Nat} {cs : List (Val × Nat)} (hit : d ∈ ds)
    (same : cs.length = ds.length) :
    (((ds.zip cs).foldl (fun t x => t.set x.1 x.2.2) s).regs d).isSome := by
  apply fold (A := Nat × Val × Nat) (xs := ds.zip cs) (f := Prod.fst) (g := fun x => x.2.2)
  right
  rw [List.map_fst_zip (by omega)]; exact hit

private theorem parts {w ds a} (hit : d ∈ ds)
    (ht : Took e s (.unpack w ds a) r s') : (s'.regs d).isSome := by
  obtain ⟨_,h⟩ := ht
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨x,_,_,rfl⟩ := h
  exact fold (xs := ds.zipIdx) (f := Prod.fst) (g := fun p => x / 2 ^ (p.2 * w) % 2 ^ w)
    (.inr (by simpa [List.zipIdx_map_fst] using hit))

private theorem defined_load {mode sp k ds a} (hit : d ∈ ds)
    (ht : Took e s (.ld mode sp k ds a) r s') : (s'.regs d).isSome := by
  obtain ⟨_,h⟩ := ht
  simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,_,guard,_,rfl⟩ := h
  exact vector hit ((Option.guard_eq_some' _).mp guard).1

private theorem defined_cell [DecidableEq L] {sh ds a o h} (hit : d ∈ ds)
    (ht : Took e s (.tcLd sh false ds a o h) r s') (live : s'.fault = false) : (s'.regs d).isSome := by
  obtain ⟨_,step⟩ := ht
  obtain ⟨_,_,_,hc,hl,_,step⟩ := tcLdStep_cases step
  rcases tcIssue_cases step with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
  · refine fold (f := Prod.fst) (g := Prod.snd) (.inr ?_)
    rw [List.map_fst_zip (by simp [tcPack, hl, Front.tcCells_length hc])]
    exact hit
  · cases live

set_option maxHeartbeats 650000 in
theorem written [DecidableEq L] {u} (hu : uses i = some u) (ht : Took e s i r s') (ok : s'.fault = false)
    (hit : d ∈ Instr.dsts i) : (s'.regs d).isSome := by
  unfold uses at hu
  split at hu
  case' h_10 =>
    obtain ⟨p,he,-⟩ := Option.bind_eq_some_iff.mp hu
    fun_cases port i <;> simp only [port] at he
    all_goals try split at he
    all_goals cases he
  case' h_4 fld => cases fld
  all_goals simp only [Instr.dsts,List.not_mem_nil,List.map_nil,List.mem_cons,or_false] at hit
  all_goals try contradiction
  all_goals try exact parts hit ht
  all_goals try exact defined_load hit ht
  all_goals try exact defined_cell hit ht ok
  all_goals
    obtain ⟨_,h⟩ := ht
    simp only [Instr.step,iter,runBody,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    try cases_type* And Exists
    try subst_vars
  all_goals try simp [TState.set,TState.adv]
  all_goals
    obtain ⟨_,_,eq,hreg⟩ := meetStep_unfaulted ‹_› ok
    rw [hreg]
    first
      | obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp eq
      | cases eq
    try rcases hit with rfl|rfl
    all_goals simp [TState.set]
    all_goals split <;> rfl

end Lachesis.Flow.Barriers.Operands
