import Kernels.FA4SplitContext.MatrixSafeConflicts
import Kernels.FA4SplitContext.MatrixLifetimeProof
import Kernels.FA4SplitContext.SoftOrderPrior
import Kernels.FA4SplitContext.CorrChainSeparate
import Kernels.FA4SplitContext.CorrChainPrior

/-! # All tensor cells are safe in every issued prefix -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

theorem Seat.traffic (F : Frame H) (E : W15.Election H) (U : H.Units)
    (K : Soft.Certified H) (C : Corr.Fix.Certified H) : Seat.Traffic H := by
  obtain ⟨G,D,R⟩ := W15.inputs F E
  have N := Seat.numeric F
  have where_ {x row col} {e z : H.E} {b} (ev : H.X.ev e=.unit z b)
      (hit : H.X.In e (some 1,.cell x row col)) : UnitCell H x row col e := by
    rcases lt_or_ge col 128 with low|high
    · exact (Soft.Order.identify C F D G R U K N low ev hit
        (Soft.Feed.protocol F D G R K C (by omega))).1
    exact (Corr.Fix.Guard.identify C F D G R U K high ev hit).1
  refine ⟨@where_,?_,?_⟩
  · intro x row col e w left right wr diff
    obtain ⟨_,_,a⟩ := left.unit
    obtain ⟨_,_,b⟩ := right.unit
    have order : H.X.Cause e w ∨ H.X.Cause w e ∨
        (H.X.SameUnit e w ∧ ¬(H.X.operand? w).any (· != .acc)) := by
      rcases lt_or_ge col 128 with low|high
      · exact Soft.Order.units_ordered C F D G R U K N low a b left.hit right.hit wr
      exact Corr.Fix.Guard.separate C F D G R U K high a b left.hit right.hit wr
    exact order.imp_right fun h => h.resolve_right (fun bad => bad.2 (diff bad.1))
  intro x row col e cell rd
  obtain ⟨_,_,ev⟩ := cell.unit
  have before : ∃ h, (∃ d b, H.X.ev h=.unit d b) ∧ H.X.Writes h ∧
      H.X.In h (some 1,.cell x row col) ∧ h≠e ∧ H.X.Cause h e := by
    rcases lt_or_ge col 128 with low|high
    · exact Soft.Order.prior_write C F D G R U K N low ev cell.hit rd
    exact Corr.Fix.Guard.prior C F D G R U K high ev cell.hit rd
  obtain ⟨h,⟨_,_,unit⟩,wr,hit,ne,ca⟩ := before
  exact ⟨h,where_ unit hit,wr,ne,ca⟩

theorem protect (F : Frame H) (E : W15.Election H) (U : H.Units)
    (K : Soft.Certified H) (C : Corr.Fix.Certified H)
    (x row col : Nat) {done : Prop} : H.X.Protected (some 1,.cell x row col) done :=
  (Seat.traffic F E U K C).protect F E U (lifetime F E U C) x row col

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.protect
