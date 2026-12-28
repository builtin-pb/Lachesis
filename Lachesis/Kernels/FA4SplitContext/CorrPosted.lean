import Kernels.FA4SplitContext.W15All
import Kernels.FA4SplitContext.CorrDelivered
import Kernels.FA4SplitContext.W15Actual

/-! # The two forward words requested by combine
Any entry to combine ensures both correction lanes have exited. The
witnesses use the CTA selected for the row by the forward ticket map. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Exec
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {w : H.E}
  {b i h s e : Nat}

theorem correction_exit (ht : t.1.val = 2)
    (ev : H.X.ev w = .own t (t,0) 0 (.asyncWait .start)) (hu : u.1.val=1) :
    ∃ q k e, H.X.ev e = .own u q k .exit :=
  H.exited (w:=w) ⟨t,by simp [thOf,ev],.inl ⟨⟨_,_,_,ev⟩,H.prereq (by omega)⟩⟩

theorem Replayed.lane (R : Replayed H) (B : Block c) {j : Nat} (hj : j/128=2) :
    ∃ u : S.Thread, u.1.val=1 ∧ u.2.1.val=c.owner B.b (256*B.m) B.h B.s ∧ u.2.2.val=j ∧
      ∃ A F z, Nonempty (Along 0 (B.trace p f u A F z) (H.runs u)) := by
  have hx := H.contract.owner_lt_grid B.hb B.hm B.hh B.hs
  obtain ⟨t₀,k,cta,_⟩ := W15.lane_zero H hx
  obtain ⟨u,hu,cta',tid⟩ := W15.at_lane H k (l:=j) (by omega)
  have at_x := cta'.trans cta
  exact ⟨u,hu,at_x,tid,R.active hu (by omega) B at_x.symm⟩

theorem Replayed.posted (R : Replayed H) (G : Frame H) (ht : t.1.val = 2)
    (ev : H.X.ev w = .own t (t,0) 0 (.asyncWait .start))
    (hb : b < c.batch) (hi : i < c.nq b) (hh : h < 16) (hs : s < c.count b) (he : e < 128) :
    ∃ x o z, Once f.ℓ H.X (1,x) (c.base .part + 4*c.vector (c.q b+i) h e s) 4 o ∧
      Once f.ℓ H.X (1,x) (c.base .logs + 4*c.logIndex (c.q b+i) h s) 4 z := by
  let B := Block.forRow H.contract hb hi hh hs
  let x := c.owner B.b (256*B.m) B.h B.s
  obtain ⟨l,hl,xl,tl,_,_,_,⟨L⟩⟩ := R.lane B (corrLanes i e).1
  obtain ⟨u,hu,xu,tu,_,_,_,⟨V⟩⟩ := R.lane B (corrLanes i e).2
  obtain ⟨_,_,_,lo⟩ := correction_exit ht ev hl
  obtain ⟨_,_,_,ve⟩ := correction_exit ht ev hu
  have pl := (H.exit_last lo).1
  have pu := (H.exit_last ve).1
  obtain ⟨_,_,log⟩ := R.log G hl pl L (i:=i) rfl hi tl
  have vec := R.vector G hu pu V (i:=i) rfl hi he tu
  rw [xl] at log
  rw [xu] at vec
  exact ⟨x,_,_,vec,log⟩

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Replayed.posted
