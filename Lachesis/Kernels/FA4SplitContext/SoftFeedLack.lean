import Kernels.FA4SplitContext.SoftFeedPosts
import Kernels.FA4SplitContext.SoftFeedPlan
import Kernels.FA4SplitContext.SoftSignalNeed

/-! # Reducing missing matrix arrivals to waiting lanes

The lower word uses seats 0..127 for the softmax lanes and 128..255
for correction. The upper word uses one seat per softmax warp. The
release may be missing because a peer of the selected lane is behind. -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Tile
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {σ : Stall c S p f a} {t : S.Thread} {B : Block c} {u j : Nat} {w : Port}

theorem missing (C : Certified σ.H) (R : Corr.Fix.Certified σ.H)
    (D : W15.Domains σ.H) (G : W15.Setup σ.H) (returns : W15.Returns σ.H)
    (rnd : σ.Round 1) (ht : t.1.val=1)
    (owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val)
    (hu : u<2) (hw : w≠.score) (hj : j<size B)
    (lack : ¬(plan σ.H t.2.1.val u).Filled w j) :
    (∃ s : S.Thread, Link.Lane t.2.1.val u s ∧ EarlierNeed σ s B j) ∨
      (w=.lower ∧ ∃ s : S.Thread, Link.Lane t.2.1.val 2 s ∧ ¬∃ a, CorrPost σ.H s u j a) := by
  unfold Exec.Ring2.Plan.Filled at lack
  rw [Port.slots] at lack
  push Not at lack
  obtain ⟨d,lt,no⟩ := lack
  cases w with
  | score => contradiction
  | lower =>
    change d<256 at lt
    rcases lt_or_ge d 128 with soft|correct
    · obtain ⟨s,hs,hx,tid⟩ := W15.at_lane σ.H ht (l:=128*u+d) (by omega)
      have small : s.2.2.val<256 := by omega
      have absent : ¬Signal σ.H s B j 112 11 := by
        intro h
        obtain ⟨e,sent⟩ := lower_post small hj h
        exact no e (Offer.low ⟨hs,hx,by omega⟩ (by omega) sent)
      obtain ⟨v,hv,vx,warp,prior⟩ :=
        missing_lower C R D G returns rnd hs small (owner.trans hx.symm) hj absent
      exact .inl ⟨v,⟨hv,vx.trans hx,by omega⟩,prior⟩
    obtain ⟨s,hs,hx,tid⟩ := W15.at_lane σ.H ht (l:=128+d) (by omega)
    have lane : Link.Lane t.2.1.val 2 s := ⟨hs,hx,by omega⟩
    exact .inr ⟨rfl,s,lane,fun ⟨a,sent⟩ => no a (Offer.corrected lane (by omega) sent)⟩
  | upper =>
    change d<4 at lt
    let winner := Fin.ofNat 32 (f.ℓ.leader t.2.1.val (4*u+d) full)
    obtain ⟨s,hs,hx,tid⟩ := W15.at_lane σ.H ht (l:=32*(4*u+d)+winner.val) (by omega)
    have small : s.2.2.val<256 := by omega
    have won : lead f s = (S.prog.env s).lane := by
      apply Fin.ext
      rw [lead,hx,show s.2.2.val/32=4*u+d by omega,Tile.lane]
      change winner.val=_
      omega
    have absent : ¬Signal σ.H s B j 128 17 := by
      intro h
      obtain ⟨e,sent⟩ := upper_post small hj won h
      exact no e (Offer.high ⟨hs,hx,by omega⟩ (by omega) won sent)
    obtain ⟨v,hv,vx,warp,prior⟩ :=
      missing_upper C R D G returns rnd hs small (owner.trans hx.symm) hj won absent
    exact .inl ⟨v,⟨hv,vx.trans hx,by omega⟩,prior⟩

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.missing
