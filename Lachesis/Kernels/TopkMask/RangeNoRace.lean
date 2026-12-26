import Kernels.TopkMask.RangeRace
import Kernels.TopkMask.RadixSharedSafe
import Kernels.TopkMask.RadixTeamBound

/-! # Race freedom on the admitted events

A non-resource access can only be to parameters, a host allocation
or one block's shared memory. A shared election needs a bound from
the current launch. Its global bin load witnesses a started launch. -/

namespace Lachesis.TopkMask.History
open Front Exec Radix
set_option Elab.async false
variable {S : Launches}

theorem no_race (H : History S) (clean : ¬H.X.Failed)
    (T : ∀ t, H.Trace t) (F : ∀ t, (T t).Finish)
    (timelines : ∀ κ, (∃ t : S.Thread, t.1 = κ ∧ ∃ e, H.X.thOf e = some t) →
      ∀ g < groups S.launches[κ].ℓ, ∀ u < 256, ∀ s < 3, ∃ n D, Timeline T F κ g u s n D)
    (bounds : ∀ {κ c i} (A : Crew T κ c i) {d}, A.Ready d 22 →
      (∃ t : S.Thread, t.1 = κ ∧ ∃ e, H.X.thOf e = some t) →
      ∀ j < 256, A.sums d 0 j ≤ maxGlobal) : ¬H.X.Race := by
  rintro ⟨l,race⟩
  by_cases res : H.X.space l = .res
  · exact (Resources.safe H.resources res).1 race
  obtain ⟨_,_,w,_,hi,_,hl,_⟩ := id race
  obtain ⟨_,_,_,_,he,win,_⟩ := H.scalar hi (.inr w) hl res
  rcases (H.byte_of he win hl).space with g|p|⟨s,_⟩
  · exact H.global_safe T F timelines g race
  · exact H.param_safe p race
  · refine H.shared_safe clean T ?_ s race
    intro κ c i A d ready
    obtain ⟨e,_,⟨r⟩⟩ := (ready.mono (by decide : 6 ≤ 22)).read_bin (by decide : 0 < 256)
    exact bounds A ready ⟨_,A.launch 0 (by decide),e,by simp [thOf,r.event]⟩

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.no_race
