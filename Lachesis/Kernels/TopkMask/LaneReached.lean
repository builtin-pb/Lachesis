import Kernels.TopkMask.LaneMeetings
import Kernels.TopkMask.RadixTimeline

/-! # An acquired meeting certifies a full triple of tickets -/

namespace Lachesis.TopkMask.History.Group
open Front Exec Classical
variable {S : Launches} {H : History S} {κ : Fin S.launches.length}
    {raw fp : List (Option Nat × Loc)} {A : Finset H.E} {phase cta : H.E → Nat}
    {N q : Nat} {ordinary : Nat → Bool} {addr : Option Nat}

theorem reached (P : H.Group κ raw fp A phase cta N)
    (h : (P.schedule ordinary addr).Reached q) :
    3*(Radix.meeting ordinary q+1) ≤ A.card := by
  obtain ⟨j,le,e,poll|exit⟩ := h
  · obtain ⟨a,ha,_,enough⟩ := P.successful poll
    have := MbWord.rank_lt_card ha H.ok
    have := Radix.meeting_mono ordinary le
    omega
  · obtain ⟨a,ha,value,_⟩ := exit
    rw [P.counter.reads H.ok ha] at value
    have := Val.num.inj value
    have := MbWord.rank_lt_card ha H.ok
    have := Radix.meeting_mono ordinary le
    omega

end Lachesis.TopkMask.History.Group
#print axioms Lachesis.TopkMask.History.Group.reached
