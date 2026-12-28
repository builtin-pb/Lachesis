import Kernels.SpeculativeTree.FinePhaseNeed

/-! # Shared gather instructions on either side of the scan -/

namespace Lachesis.SpeculativeTree.Fine
open Front
open Chunk (firstWord width)
open CoarseStage (crossing)
open FinalShared (bytes dynName)
variable {S : Launches} {t : S.Thread} {x : Batch}
  {i m y c : Nat} {test : Record → Prop} {r : Record} {a : Access Location Empty .thread}

theorem gatherInput {f : Nat → Nat} (ok : GatherReads (S:=S) t f test)
    (lead : t.2.2.val = 0) (hr : (i,r) ∈ gatherEvents t f 1)
    (ha : Ev.acc a ∈ r.own.flatten)
    (value : ∀ w, 0 < w → w < 32 → Fetch x t y m (bytes t dynName (32+4*w)) (f w)) :
    Input x t y m test r a (i < totalSteps t) := by
  obtain ⟨g,hg,e⟩ := List.mem_map.mp hr
  have hg := List.mem_range.mp hg
  cases e
  refine ⟨by rw [totalSteps,ite_eq_left lead]; interval_cases g <;> decide,
    (ok g hg _).mpr (by intros; rfl),?_⟩
  simp only [warpRead,readVec,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_map] at ha
  obtain ⟨⟨fp,j⟩,hj,eq⟩ := ha
  cases eq
  have h := List.mk_mem_zipIdx_iff_getElem?.mp hj
  rw [AllReduce.sharedVec,List.getElem?_map] at h
  obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hk
  simp only [List.length_range] at lt
  have bounds : 0 < firstWord g+j ∧ firstWord g+j < 32 := by
    interval_cases g <;> simp [firstWord,width] at lt ⊢ <;> omega
  simp only [List.getElem_range,show 32+4*firstWord g+j*4 = 32+4*(firstWord g+j) by omega]
  exact ⟨_,rfl,.shared (value _ bounds.1 bounds.2)⟩

theorem totalInput {d : Told} (hc : crossing x t.2.1.val = some c) :
    Section x t y 3 (totalSteps t) (totalAllow (S:=S) x t c) (totalEvents x t c 0 d) := by
  intro i r hr a ha need
  rcases List.mem_append.mp hr with hr|bar
  · split at hr
    next ht =>
      rcases List.mem_append.mp hr with g|st
      · exact gatherInput (totalOK.gather ht) ht g ha fun _ => .sum hc ht
      cases List.mem_singleton.mp st; exact (need.write ha).elim
    cases hr
  cases List.mem_singleton.mp bar
  exact (need.barrier ha).elim

theorem maximumInput {d : Told} (hc : crossing x t.2.1.val = some c)
    (miss : index x t.2.1.val = x.vocab) :
    Section x t y 10 (totalSteps t) (maximumAllow (S:=S) x t c) (maximumEvents x t c 0 d) := by
  intro i r hr a ha need
  rcases List.mem_append.mp hr with hr|bar
  · split at hr
    next ht =>
      rcases List.mem_append.mp hr with g|st
      · exact gatherInput (maximumOK.gather ht) ht g ha fun _ => .latest hc miss ht
      cases List.mem_singleton.mp st; exact (need.write ha).elim
    cases hr
  cases List.mem_singleton.mp bar
  exact (need.barrier ha).elim

end Lachesis.SpeculativeTree.Fine
