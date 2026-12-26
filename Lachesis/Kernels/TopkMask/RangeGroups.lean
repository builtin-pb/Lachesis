import Kernels.TopkMask.RangeReady
import Kernels.TopkMask.LaneGroups
import Kernels.TopkMask.RadixBinLast

/-! # What the three CTAs leave in their record

The ticket winner and its lanes have executed every clearing
store. The schedule places that store after each earlier use
of its bin. Finally the winner releases the counter itself. -/

namespace Lachesis.TopkMask.History
open Front
variable {S : Launches}

theorem ready_of_groups (H : History S) (T : ∀ t, H.Trace t) (F : ∀ t, (T t).Finish)
    (κ : Fin S.launches.length)
    (all : ∀ g < groups S.launches[κ].ℓ, ∃ A phase cta N,
      H.Group κ (rawCounter κ.val g) (counter g) A phase cta N ∧
      H.Exits κ g T F A phase cta N ∧ H.Releases κ g T F A ∧
      ∀ u < 256, ∀ s < 3, ∃ n D, Radix.Timeline T F κ g u s n D) :
    Ready H.X κ.val := by
  apply H.ready_of_words κ
  · intro g hg u hu s hs _
    obtain ⟨_,_,_,_,group,exits,_,schedule⟩ := all g hg
    obtain ⟨t,z,reset⟩ := exits.cleared group hs hu
    obtain ⟨_,_,timeline⟩ := schedule u hu s hs
    exact ⟨t,reset.launch,z,timeline.last reset⟩
  · intro g hg
    obtain ⟨_,_,_,_,group,exits,releases,_⟩ := all g hg
    exact exits.release group rfl releases

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.ready_of_groups
