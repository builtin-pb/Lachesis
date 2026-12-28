import Kernels.FA4SplitContext.CorrSharedOrder
import Kernels.FA4SplitContext.CorrPadUnique
import Kernels.FA4SplitContext.CorrBarrierJoin

/-! # The writer that remains on each shared output byte
The input region can have earlier fills. Those require the cross-warp
argument via F2568. Within the epilogue, the swizzle is injective. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Exec
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a}

theorem Certified.ordered (R : Certified H) (markers : Transpose.Recordings H)
    (earlier : ∀ {t : S.Thread} {s g d k q w v}, t.1.val=1 → t.2.2.val/128=2 →
      s<2 → g<16 → d<2 → k<4 →
      H.X.ev w = .own t (t,q) 0 (.acc ⟨atCell t s g d k,.write .weak v⟩) →
      ∀ b, H.X.Writes b → ¬H.X.IsInit b → H.X.Overlap b w →
        H.X.Cause b w ∨ ∃ u : S.Thread, u.1.val=1 ∧ u.2.2.val/128=2 ∧
          ∃ j i fp y, H.X.ev b = .own u (u,j) i (.acc ⟨fp,.write .weak y⟩)) :
    SharedOrder H := by
  refine ⟨markers.joined,?_⟩
  intro t s g d k i q w v ht wt hs hg hd hk _ _ _ ev b wr ni ov
  rcases earlier ht wt hs hg hd hk ev b wr ni ov with prior|⟨u,hu,wu,_,_,_,_,ev'⟩
  · exact .inr prior
  obtain ⟨l,hb,hw⟩ := ov
  obtain ⟨_,_,rfl⟩ := W15.shared_byte (show l ∈ atCell t s g d k by
    rwa [In,W15.shared_fp ev] at hw)
  exact .inl (R.pad_unique hu ht wu wt ev' ev hb hw)

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Certified.ordered
