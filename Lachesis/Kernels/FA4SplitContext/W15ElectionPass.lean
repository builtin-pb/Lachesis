import Kernels.FA4SplitContext.W15ElectionAction
import Kernels.FA4SplitContext.W15ElectionBranch

/-! # The rendezvous ordinal determines which records to compare -/
namespace Lachesis.FA4SplitContext.W15.Uniform
open Front Flow Combine.Control
open Dispatch (Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {m i i' j j' pc d : Nat} {o o' : Offer}
  {s z s' z' : State} {r r' : Record}

theorem Lane.offer (P : Lane H t m i o j s) (direct : joinAt s.pc = s.pc)
    (now : s.meets=m) (meets : (Tile.lineAt s.pc).2.mask.isSome) : o.site=s.pc := by
  obtain ⟨_,z,_,step,⟨_,_,hit⟩|rest⟩ := P.one
  · exact hit
  have bound := rest.limit
  rw [tick P.toJourney (P.moving direct).1 step,if_pos meets,now] at bound
  omega

theorem Paired.decompose (P : Paired H t u m i i' o o' j j' s s')
    (direct : joinAt s.pc=s.pc) :
    o.site=o'.site ∨
      ∃ r r' z z', Steps H t u m i i' o o' j j' s s' r r' z z' := by
  have right : joinAt s'.pc=s'.pc := by rw [←P.pc]; exact direct
  by_cases first : s.meets=m ∧ (Tile.lineAt s.pc).2.mask.isSome
  · have l := P.left.offer direct first.1 first.2
    have h := P.right.offer right (P.num.symm.trans first.1) (by rw [←P.pc]; exact first.2)
    exact .inl (l.trans (P.pc.trans h.symm))
  obtain ⟨r,z,hr,step,here|rest⟩ := P.left.one
  · exact (first ⟨here.1,here.2.1⟩).elim
  obtain ⟨r',z',hr',step',here|rest'⟩ := P.right.one
  · exact (first ⟨P.num.trans here.1,by rw [P.pc]; exact here.2.1⟩).elim
  exact .inr ⟨r,r',z,z',P,hr,hr',step,step',rest,rest'⟩

theorem Steps.clock (P : Steps H t u m i i' o o' j j' s s' r r' z z')
    (direct : joinAt s.pc=s.pc) :
    z.meets=z'.meets ∧ ((Tile.lineAt s.pc).2.mask.isSome →
      issuing s.pc (Tile.lineAt s.pc) ∧ s.meets < m) := by
  have da := P.left.moving direct
  have db := P.right.moving (by rw [←P.pc]; exact direct)
  have n := tick P.left.toJourney da.1 P.step
  have n' := tick P.right.toJourney db.1 P.step'
  constructor
  · rw [n,n',P.pc,P.num]
  intro mask
  have bound := P.rest.limit
  rw [n,if_pos mask] at bound
  exact ⟨(Bool.or_eq_true_iff.mp da.1).resolve_left (by simp [mask]),bound⟩

end Lachesis.FA4SplitContext.W15.Uniform
#print axioms Lachesis.FA4SplitContext.W15.Uniform.Paired.decompose
