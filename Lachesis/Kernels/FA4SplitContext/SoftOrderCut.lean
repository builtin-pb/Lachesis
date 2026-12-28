import Proofs.Kit.Matrix.Handoff
import Kernels.FA4SplitContext.SoftOrderScript
import Kernels.FA4SplitContext.CorrChainEarly

/-! # A product visible on either side of a score commit

If the product is earlier, that commit reports its completion.
Otherwise the product follows a parity wait on the release word
selected by the reused cell, at least as far as that commitment. -/
namespace Lachesis.FA4SplitContext.Soft.Order.Route
open Front Flow Exec Prepare Tile Feed
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {i j n u b : Nat} {st : State}
  {z : H.E} {Q : Combine.Path H t (Matrix.working c p f t b) st n}
  {hi : Bool} {y : Entry Location}

theorem compare (A : Schedule H t.2.1.val u (port hi))
    (lane : MatrixLane t.2.1.val t) (won : lead f t=(S.prog.env t).lane)
    (ok : Combine.Checked Q (Matrix.working c p f t b).length)
    (pt : Combine.Point Q i j)
    {col dims ws} (ev : H.X.ev z=.own t (t,i) 0 (.issue (.mma col dims ws)))
    (site : (Matrix.working c p f t b)[j]?=some y)
    (use : Uses t.2.1.val u hi y) :
    Cross H t u (port hi) i z := by
  exact cross A lane won ok pt ev (fun _ _ v get shape earlier =>
    (Passage.work won).between get ⟨_,v,shape⟩ site use earlier)

end Lachesis.FA4SplitContext.Soft.Order.Route
#print axioms Lachesis.FA4SplitContext.Soft.Order.Route.compare
