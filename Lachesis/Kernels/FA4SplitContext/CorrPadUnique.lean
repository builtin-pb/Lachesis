import Kernels.FA4SplitContext.CorrCell

/-! # No two stores by correction lanes can alias on their shared tile -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Exec
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {w e : H.E} {l : Loc}
  {q k i j d s v q' k' v' : Nat} {fp fp' : List Location}

theorem Certified.pad_unique (R : Certified H) (ht : t.1.val=1) (hu : u.1.val=1)
    (wt : t.2.2.val/128=2) (wu : u.2.2.val/128=2)
    (ev : H.X.ev w = .own t (t,q) k (.acc ⟨fp,.write .weak v⟩))
    (ev' : H.X.ev e = .own u (u,q') k' (.acc ⟨fp',.write .weak v'⟩))
    (hit : H.X.In w (some 1,l)) (hit' : H.X.In e (some 1,l)) : w=e := by
  obtain ⟨_,inj,_,hn,_⟩ := H.graph
  obtain ⟨B,cta⟩ := R.busy ht wt ev
  have active := R.active ht wt B cta
  unfold Block.itinerary at active
  obtain ⟨_,P,good⟩ := active
  obtain ⟨_,hs,_,hg,_,hd,_,hi,j,x,hx,pc,named,pos,loc,_⟩ := cell_place wt good hn ev hit
  have same : t=u := by
    obtain ⟨C,cta'⟩ := R.busy hu wu ev'
    have active' := R.active hu wu C cta'
    unfold Block.itinerary at active'
    obtain ⟨_,Q,good'⟩ := active'
    obtain ⟨_,hs',_,hg',_,hd',_,hi',_,_,_,_,_,_,loc',_⟩ := cell_place wu good' hn ev' hit'
    obtain ⟨block,lane,_⟩ := cell_unique wt wu hs hg hd hi hs' hg' hd' hi' loc loc'
    exact Combine.same_thread (ht.trans hu.symm) block lane
  subst u
  obtain ⟨_,hs',_,hg',_,hd',_,hi',j',x',hx',pc',named',pos',loc',_⟩ := cell_place wt good hn ev' hit'
  obtain ⟨_,_,rfl,rfl,rfl,rfl⟩ := cell_unique wt wt hs hg hd hi hs' hg' hd' hi' loc loc'
  have same : j=j' := by
    have left := pc_lt (B.ending_order t (Block.finals H B t) (Block.packed H B t)) hx hx'
    have right := pc_lt (B.ending_order t (Block.finals H B t) (Block.packed H B t)) hx' hx
    omega
  rw [same] at pos
  obtain rfl := pos.same_index pos'
  exact inj (named.trans named'.symm)

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Certified.pad_unique
