import Kernels.TopkMask.ShapeTrace

/-! # The only polling address -/

namespace Lachesis.TopkMask.History
open Front

theorem test_address {S : Launches} {H : History S} {t : S.Thread} {e : H.E}
    {i k : Nat} {addr order cond v}
    (he : H.X.ev e = .own t (t,i) k (.acc ⟨addr,.read order (.test cond) v⟩)) :
    addr = stateWord t 3080 := by
  obtain ⟨_,_,shape,_,own⟩ := H.shape he
  rcases shape own with ⟨_,_,h⟩|⟨_,_,meet⟩
  · exact h
  obtain ⟨_,h|h|h|h⟩ := meet.access own <;> cases h

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.test_address
