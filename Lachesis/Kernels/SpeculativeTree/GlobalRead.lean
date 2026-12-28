import Kernels.SpeculativeTree.ReadChunk
import Kernels.SpeculativeTree.ReadFinal
import Kernels.SpeculativeTree.GlobalSafe
import Kernels.SpeculativeTree.FinePhaseWindows

/-! # Match global loads to the input windows of their plans -/
namespace Lachesis.SpeculativeTree.History
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch}

theorem readers (H : History S programs n calls) (present : ∀ t, H.Present t)
    (P : Fine.Plans H)
    (full : ∀ (t : S.Thread) (ht : t.1.val%3 = 2),
      (P.atThread t ht).lane.cut = (H.runs t).length) : H.Readers := by
  intro t e i k v ls he hit
  have cases : t.1.val%3 = 0 ∨ t.1.val%3 = 1 ∨ t.1.val%3 = 2 := by omega
  rcases cases with ht|ht|ht
  · exact H.walk_view ht he hit
  · exact H.chunk_view ht present he hit
  let Q := P.atThread t ht
  obtain ⟨d,j,hj,h⟩ := H.own he
  obtain rfl : i = d := (Prod.mk.inj hj).2
  unfold ownAt at h
  have cut : i < Q.lane.cut := by
    obtain ⟨_,hr,_⟩ := Option.bind_eq_some_iff.mp h
    rw [show Q.lane.cut = _ from full t ht]
    exact (List.getElem?_eq_some_iff.mp hr).1
  rw [Q.lane.agree _ cut] at h
  simp only [Option.bind_some] at h
  rcases (Q.walk.path.at_step (Nat.zero_le i) (cut.trans_le Q.lane.before)).2 with silent|hr
  · rw [silent] at h; cases k <;> cases h
  obtain ⟨st,hs,ha⟩ := Option.bind_eq_some_iff.mp h
  have mem := List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? ha⟩
  obtain ⟨_,_,_,_,ans⟩ := Q.inputs ht hr cut.le mem ⟨rfl,by simp [Op.writes],.inr ⟨_,rfl⟩⟩
  exact H.final_view ht ans hit

end Lachesis.SpeculativeTree.History
