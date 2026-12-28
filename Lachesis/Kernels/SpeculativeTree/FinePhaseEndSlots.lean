import Kernels.SpeculativeTree.FinePhaseSlot

/-! # Flag, edge, atomic and fallback meetings -/

namespace Lachesis.SpeculativeTree.Fine
open Front
variable {S : Launches} {t : S.Thread} {p : Plan} {x : Batch} {c : Nat}
  {u v : Told} {d : Candidate} {a : Proposals}

theorem flagBar :
    Slot (S:=S) t (compared p x t c u v) (p.count+20) (warpMeets t) 572 none := by
  apply Slot.earlier
  exact Slot.new (by decide) u (List.mem_cons_of_mem _ List.mem_cons_self) receive.free

theorem edgeBar :
    Slot (S:=S) t (compared p x t c u v) (p.count+21+(edgeSteps t-1)) (warpMeets t+1)
      581 none := by
  apply Slot.new _ v
  · exact List.mem_append_right _ (by rw [zero_add]; exact List.mem_cons_self)
  · exact receive.checked (sites:=fun _ => none) rfl
  · unfold edgeSteps; split <;> decide

theorem proposalBar :
    Slot (S:=S) t (proposed p x t c a) (p.count+(minSteps x t c-1)) (warpMeets t+2)
      594 none := by
  apply Slot.new _ a.sync
  · apply List.mem_append_right
    simp only [List.mem_singleton,Prod.mk.injEq,minSteps]
    exact ⟨by omega,rfl⟩
  · exact receive.free
  · simp only [minSteps]; omega

theorem hitBar (h : index x t.2.1.val ≠ x.vocab) :
    Slot (S:=S) t (fallbackPlan p x t c d u) (p.count+7) (warpMeets t+3) 660 none := by
  rw [fallbackPlan,ite_eq_right h]
  apply Slot.new _ u
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact receive.checked (sites:=fun pc => if pc = 611 then
      some (proposes x t.2.1.val c (t.2.2.val/32)) else none) rfl
  · decide

theorem reduxSlot (h : index x t.2.1.val = x.vocab) :
    Slot (S:=S) t (fallbackPlan p x t c d u) (p.count+11) (warpMeets t+3) 611
      (some (proposes x t.2.1.val c (t.2.2.val/32))) := by
  rw [fallbackPlan,ite_eq_left h]
  apply Slot.earlier
  apply Slot.new _ d.sent
  · apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_cons_of_mem
    simp only [transmission,proposes,Nat.div_add_mod]
    exact List.mem_cons_self
  · exact receive.checked (sites:=fun pc => if pc = 611 then
      some (proposes x t.2.1.val c (t.2.2.val/32)) else none) rfl
  · unfold candidateSteps; omega

theorem candidateBar (h : index x t.2.1.val = x.vocab) :
    Slot (S:=S) t (fallbackPlan p x t c d u) (p.count+(candidateSteps t-1))
      (warpMeets t+4) 615 none := by
  rw [fallbackPlan,ite_eq_left h]
  apply Slot.earlier
  apply Slot.new _ d.sync
  · apply List.mem_append_right
    simp only [List.mem_singleton,Prod.mk.injEq,candidateSteps]
    exact ⟨by omega,rfl⟩
  · exact receive.checked (sites:=fun pc => if pc = 611 then
      some (proposes x t.2.1.val c (t.2.2.val/32)) else none) rfl
  · unfold candidateSteps; omega

theorem maxBar (h : index x t.2.1.val = x.vocab) :
    Slot (S:=S) t (fallbackPlan p x t c d u) (p.count+candidateSteps t+(totalSteps t-1))
      (warpMeets t+5) 660 none := by
  rw [fallbackPlan,ite_eq_left h]
  apply Slot.new _ u
  · exact List.mem_append_right _ (by rw [zero_add]; exact List.mem_cons_self)
  · exact receive.checked (sites:=fun _ => none) rfl
  · unfold totalSteps; split <;> decide

theorem exitBar {d : Trace} :
    Slot (S:=S) t (d.plan x t) (d.beforeExit x t).count (lastMeet x t) 661 none := by
  rw [←Nat.add_zero (d.beforeExit x t).count]
  apply Slot.new _ d.last
  · exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  · exact receive.checked (sites:=fun _ => none) rfl
  · unfold exitSteps storeSteps; split <;> omega

end Lachesis.SpeculativeTree.Fine
