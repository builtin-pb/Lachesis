import Kernels.FA4SplitContext.CorrReplay
import Kernels.FA4SplitContext.CombineForecast

/-! # Unique ordinary writer for every stored partial or log byte
Overlap fixes the ticket and the lane. Comparing both events against
one replay then fixes the instruction occurrence and component. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Exec
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {w e : H.E} {l : Loc} {x : Buffer} {i : Nat}

theorem Replayed.unique (R : Replayed H) (F : Frame H)
    (hx : x ∈ [Buffer.part,.logs]) (hi : i < c.bytes x)
    (at_ : AtByte f.ℓ (c.base x+i) (none,l))
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (hit : H.X.In w (none,l))
    (wr' : H.X.Writes e) (ni' : ¬H.X.IsInit e) (hit' : H.X.In e (none,l)) : w=e := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  obtain ⟨t,ht,warp,_,_,_,_,ev⟩ := origin F hx hi at_ wr ni hit
  obtain ⟨u,hu,warp',_,_,_,_,ev'⟩ := origin F hx hi at_ wr' ni' hit'
  obtain ⟨B,cta⟩ := R.busy ht warp ev
  obtain ⟨A,G,z,⟨P⟩⟩ := R.active ht warp B cta
  obtain ⟨_,_,_,j,_,y,mem,T,named,loc⟩ := place warp P hn ev hit
  have same : t=u := by
    obtain ⟨C,cta'⟩ := R.busy hu warp' ev'
    obtain ⟨_,_,_,⟨Q⟩⟩ := R.active hu warp' C cta'
    obtain ⟨_,_,_,_,_,_,_,U,_,loc'⟩ := place warp' Q hn ev' hit'
    obtain ⟨rfl,lo,hi⟩ := H.overlap (T.room H.contract) (U.room H.contract) loc loc'
    obtain ⟨rfl,tid,_⟩ := T.unique H.contract U warp warp' lo hi
    exact Combine.same_thread (ht.trans hu.symm) (cta.symm.trans cta') tid
  subst u
  obtain ⟨_,_,_,j',_,y',mem',U,named',loc'⟩ := place warp P hn ev' hit'
  obtain ⟨rfl,lo,hi⟩ := H.overlap (T.room H.contract) (U.room H.contract) loc loc'
  obtain ⟨_,_,_,_,pc,pair⟩ := T.unique H.contract U warp warp lo hi
  have same : j=j' := by
    have left := pc_lt (B.ending_order t G z) mem mem'
    have right := pc_lt (B.ending_order t G z) mem' mem
    omega
  rw [same,pair] at named
  exact inj (named.trans named'.symm)

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Replayed.unique
