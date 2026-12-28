import Kernels.SpeculativeTree.FineAtomic
import Kernels.SpeculativeTree.FineIndex

/-! # Which indices reach the atomic and when -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open Chunk (base)
open CoarseStage (crossing)
variable {S : Launches} {t : S.Thread} {x : Batch} {d : Proposals} {j c k : Nat} {r : Record}

private theorem propose_mem {z : Nat} {v : Val} {p : Bool} :
    (k,r) ∈ propose t j z p v ↔ p ∧ k = j+1 ∧ r = takeMin t z v := by
  cases p <;> simp [propose]

theorem min_steps_bound (x : Batch) (t : S.Thread) (c : Nat) : minSteps x t c ≤ 13 := by
  have h (p : Bool) : more p ≤ 1 := by cases p <;> decide
  let f := fun i => changeAt x t.2.1.val c (base c t.2.2.val+i)
  change 9+more (f 0)+more (f 1)+more (f 2)+more (f 3) ≤ 13
  have := h (f 0)
  have := h (f 1)
  have := h (f 2)
  have := h (f 3)
  omega

theorem Proposals.bar (d : Proposals) (x : Batch) (t : S.Thread) (c j : Nat) :
    (j+minSteps x t c-1,Dispatch.barrier (S:=S) t (warpMeets t+2) 594 d.sync)
      ∈ d.events x t c j := by
  apply List.mem_append_right
  rw [List.mem_singleton]
  congr 1
  unfold minSteps
  dsimp only
  omega

theorem Proposals.cases (hc : crossing x t.2.1.val = some c) (hu : t.2.2.val < 1024)
    (h : (k,r) ∈ d.events x t c j) :
    (k = j+minSteps x t c-1 ∧ r = Dispatch.barrier (S:=S) t (warpMeets t+2) 594 d.sync) ∨
    (j ≤ k ∧ k < j+minSteps x t c-1 ∧ ∃ z v, index x t.2.1.val ≤ z ∧ z < 4096*(c+1) ∧
      r = takeMin t z v) := by
  simp only [events,List.mem_append,List.mem_singleton,Prod.mk.injEq,propose_mem] at h
  unfold minSteps
  dsimp only
  rcases h with h|h
  · right
    rcases h with ((⟨h,rfl,rfl⟩ | ⟨h,rfl,rfl⟩) | ⟨h,rfl,rfl⟩) | ⟨h,rfl,rfl⟩ <;>
      rw [h,show more true = 1 from rfl] <;>
      exact ⟨by omega,by omega,_,_,index_minimal hc (by unfold base;omega)
        (by unfold base;omega) h,by unfold base;omega,rfl⟩
  · exact .inl ⟨by omega,h.2⟩

theorem Proposals.sent (d : Proposals) (x : Batch) (t : S.Thread) (c j i : Nat) (hi : i < 4)
    (h : changeAt x t.2.1.val c (base c t.2.2.val+i)) :
    ∃ k, (k,takeMin t (base c t.2.2.val+i) (d.old i)) ∈ d.events x t c j := by
  simp only [events,List.mem_append,List.mem_singleton,Prod.mk.injEq,propose_mem]
  interval_cases i
  · exact ⟨_,.inl (.inl (.inl (.inl ⟨h,rfl,rfl⟩)))⟩
  · exact ⟨_,.inl (.inl (.inl (.inr ⟨h,rfl,rfl⟩)))⟩
  · exact ⟨_,.inl (.inl (.inr ⟨h,rfl,rfl⟩))⟩
  · exact ⟨_,.inl (.inr ⟨h,rfl,rfl⟩)⟩

end Lachesis.SpeculativeTree.Fine
