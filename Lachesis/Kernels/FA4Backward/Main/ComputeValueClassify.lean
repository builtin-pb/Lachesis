import Kernels.FA4Backward.Main.ComputeValueRect

/-! # Relating observed traffic to grants, payloads and frees -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec

set_option maxRecDepth 14000
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {H : History S} {e f : H.E}
  {d c r : Nat} {pos : S.Thread → Nat → Nat} {l : Place}

theorem Census.opening (a : Census D H pos) (g : Opens H e)
    (hit : H.X.In e (some 1,.cell c r d)) :
    GrantCells D H pos c e ∧ Single D H pos Forward.atTake (c/2*2) 3 0 e := by
  rcases a ⟨g.facts.1,.inr g.facts.2.2.1,hit⟩ with first|⟨_,_,_,x⟩|last
  · exact first
  · exact (x.payload.plain.1 g).elim
  exact (grant_free_ne g last.1.closes rfl).elim

theorem Census.closing (a : Census D H pos) (z : Closes H e)
    (hit : H.X.In e (some 1,.cell c r d)) :
    FreeCells D H pos c e ∧ Single D H pos Forward.atFree c 2 1 e := by
  rcases a ⟨z.facts.1,.inr z.facts.2.2.1,hit⟩ with first|⟨_,_,_,x⟩|last
  · exact (grant_free_ne first.1.opens z rfl).elim
  · exact (x.payload.plain.2 z).elim
  exact last

theorem Census.numerical (a : Census D H pos) (v : Visit H e (some 1,.cell c r d))
    (p : Payload H e) : ∃ t i op, Data D H pos c r d e t i op := by
  rcases a v with first|x|last
  · exact (p.plain.1 first.1.opens).elim
  · exact x
  exact (p.plain.2 last.1.closes).elim

theorem Census.only (a : Census D H pos) (cell : CellPlace l) (v : Visit H e l) :
    Opens H e ∨ Payload H e ∨ Closes H e := by
  obtain ⟨_,_,_,rfl⟩ := cell
  rcases a v with first|⟨_,_,_,x⟩|last
  · exact .inl first.1.opens
  · exact .inr (.inl x.payload)
  exact .inr (.inr last.1.closes)

theorem Census.places (a : Census D H pos) (cell : CellPlace l) : Payloads H l := by
  obtain ⟨_,_,_,rfl⟩ := cell
  intro z vz p
  obtain ⟨_,_,_,x⟩ := a.numerical vz p
  exact x.touch

theorem Census.whole (a : Census D H pos) (cell : CellPlace l) (v : Visit H e l) :
    Whole H e := by
  obtain ⟨_,_,_,rfl⟩ := cell
  rcases a v with first|⟨_,_,_,x⟩|last
  · exact first.1.whole
  · exact x.whole
  exact last.1.whole

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.Census.places
