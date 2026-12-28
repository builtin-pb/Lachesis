import Kernels.SpeculativeTree.ChunkClassify

/-! # Shared bytes belong to the issuing CTA

There is no access to another CTA's storage and no cancellation
request. Thus no access outlives the relevant shared allocation. -/

namespace Lachesis.SpeculativeTree.History
open Front Exec

variable {S : Launches} {n : Nat} {calls : Nat → Batch} (H : History S programs n calls) {e : H.E} {l : Location}

theorem no_remote : ¬H.X.Remote e l := by
  intro remote
  have no := remote.not_init
  obtain ⟨hop,hit,space,ne⟩ := remote
  obtain ⟨_,_,_,_,_,_,_,_,home,_⟩ := H.graph
  rw [home] at ne
  cases H.case_of no hop hit with
  | heap => rw [H.graph.space] at space; rcases space with h|h <;> cases h
  | @param κ _ _ p => rw [H.param_space κ p] at space; simp at space
  | shared eq _ | sync eq | meet eq => exact ne eq

theorem no_retry : ¬H.X.RetryCancel := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,issued,_⟩
  exact H.no_request issued

theorem no_outside : ¬H.X.OutsideLifetime := by
  rintro ⟨_,_,remote|⟨_,i,r,_,issued⟩,_⟩
  · exact H.no_remote remote
  unfold asyncOp at issued
  split at issued
  · next t q k c ev =>
    cases issued
    exact H.no_request ev
  · cases issued

end Lachesis.SpeculativeTree.History
#print axioms Lachesis.SpeculativeTree.History.no_retry
#print axioms Lachesis.SpeculativeTree.History.no_outside
