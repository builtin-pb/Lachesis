import Kernels.FA4SplitContext.CorrOfferTable
import Kernels.FA4SplitContext.CorrCertified

/-! # Checking all issued correction prefixes
Each warp has a single sequence of sites and offers. The proposed
scalars and tensor operands are read back from their actual records,
including every active scale ballot. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
open Dispatch (Location)
variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call}
  {p f a : Launched} {H : History c S p f a} {B : Block c}
  (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
  (N : Numeric H) (U : H.Units)

include F D G R N U

theorem verified (A : Replies H) : Certified H where
  idle {t} ht warp stop := by
    have guides : Guided H t.2.1.val (t.2.2.val/32) (Block.idleTable c (t.2.2.val/32)) := by
      intro u hu hx hw
      obtain ⟨st,⟨P⟩⟩ := standby_path H hu (by omega) (by omega)
      refine ⟨_,_,_,P,?_⟩
      rw [← hw]
      exact Block.idle_guide F D hu
    obtain ⟨st,⟨P⟩⟩ := standby_path H ht warp stop
    exact ⟨st,P,(Block.idle_guide (P:=P) F D ht).checked guides F A ht⟩
  active {t} ht warp B owner := by
    have live : t.2.1.val < c.tickets c.batch := by
      rw [← owner]
      exact (H.contract.decode_owner B.hb B.hm B.hh B.hs).2.1.trans_le (c.tickets_mono B.hb)
    have plan (u : S.Thread) (hu : u.1.val=1) (hx : u.2.1.val=t.2.1.val)
        (hw : u.2.2.val/32=t.2.2.val/32) :
        ∃ st, ∃ P : Combine.Path H u (Block.itinerary H B u) st B.fuel,
          Guide P (Block.schedule (t.2.2.val/32) (Block.allOffers H B t)) 0 0 (Block.itinerary H B u) := by
      have group : u.2.2.val/128=2 := by omega
      obtain ⟨st,⟨P⟩⟩ := Block.path H hu group B (Block.factors H B u) (Block.finals H B u)
        (Block.packed H B u) (owner.trans hx.symm)
      refine ⟨_,P,?_⟩
      rw [← hw,← Block.same_offers H B (hu.trans ht.symm) hx hw]
      exact Block.offer_table F D G R hu (by omega) ⟨N,U,hu,fun _ h => Block.trace_active group h⟩ rfl
    obtain ⟨st,P,ok⟩ := plan t ht rfl rfl
    refine ⟨st,P,ok.checked ?_ F A ht⟩
    intro u hu hx hw
    obtain ⟨s,Q,guide⟩ := plan u hu hx hw
    exact ⟨_,_,_,Q,guide⟩

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.verified
