import Kernels.FA4SplitContext.SoftFeedReady
import Kernels.FA4SplitContext.SoftValueAccum
import Kernels.FA4SplitContext.SoftValueScore
import Kernels.FA4SplitContext.SoftValueProbability

/-! # All score and probability handoffs for this CTA and row group -/
namespace Lachesis.FA4SplitContext.Soft.Order
open Front Flow Tile Tile.Matrix
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {x u : Nat} {g : Groups H}

theorem readback (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (C : Soft.Certified H) (K : Corr.Fix.Certified H) (U : H.Units)
    (exits : ∀ t : S.Thread, t.1.val=1 → ∃ q k e, H.X.ev e = .own t q k .exit)
    (all : ∀ t, H.Present t) (L : Tensor.Lifetime H)
    (owner : c.owner B.b (256*B.m) B.h B.s=x) (hu : u<2)
    (M : Recorded H B x u g) (W : Sources H B x u g) : Readback H B x u g := by
  let A : Book H B x u :=
    ⟨F,U,all,Feed.protocol F D G R C K hu,hu,L,fun t ht hx small =>
      Classical.choice ((C.active ht small B (owner.trans hx.symm)).complete (exits t ht))⟩
  exact ⟨fun _ hj _ hd => A.running M W hj hd,fun _ h _ hj _ hm => A.score M W h hj hm,
    fun _ hj _ hd => A.probability M W hj hd⟩

end Lachesis.FA4SplitContext.Soft.Order
#print axioms Lachesis.FA4SplitContext.Soft.Order.readback
