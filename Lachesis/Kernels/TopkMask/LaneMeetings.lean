import Kernels.TopkMask.LanePoll

/-! # The meeting schedule of the three leaders -/

namespace Lachesis.TopkMask.History.Group
open Front Exec Classical
variable {S : Launches} {H : History S} {κ : Fin S.launches.length}
    {raw word : List (Option Nat × Loc)} {A : Finset H.E} {phase cta : H.E → Nat}
    {N : Nat} (P : H.Group κ raw word A phase cta N)

include P

theorem successful {m : Nat} {r : H.E} (poll : H.Polls κ raw word m r) :
    ∃ b ∈ A, H.X.ReadsFrom b r ∧ 3 * (m+1) ≤ H.X.rank A b + 1 := by
  apply P.counter.answer H.ok poll.1 (P.source poll)
  obtain ⟨_,_,_,_,_,_,v,er⟩ := poll
  rw [show H.X.rv r = v by rw [rv,acc?,er]; rfl]
  exact beq_iff_eq.mp (H.ok.blocks_answers er rfl)

theorem meetings : Meetings H.X word A phase cta where
  toCounter := P.counter
  three a ha := (P.tag a ha).2
  once := P.once
  past a ha nz := by
    obtain ⟨r,poll,po⟩ := P.prev a ha nz
    obtain ⟨b,hb,src,le⟩ := P.successful poll
    exact ⟨b,hb,P.precedes poll ha hb po src,_,P.counter.increment H.ok hb,by omega⟩

def schedule (ordinary : Nat → Bool) (address : Option Nat) : Radix.Schedule H.X :=
  H.counterSchedule P.meetings κ raw ordinary address P.bytes
    (fun b hb => (P.mark b hb).2) P.outside

end Lachesis.TopkMask.History.Group
#print axioms Lachesis.TopkMask.History.Group.meetings
#print axioms Lachesis.TopkMask.History.Group.schedule
