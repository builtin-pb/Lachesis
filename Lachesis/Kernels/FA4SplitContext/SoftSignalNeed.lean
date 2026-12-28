import Kernels.FA4SplitContext.SoftDeadline

/-! # Missing packed-probability notifications

The elected release can be the last action before the return test,
with no intervening warp meeting. A peer delay still leaves a meeting
before that test, while the test itself would put the post in the
visible prefix. -/
namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Tile
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {σ : Stall c S p f a}
  {B : Block c} {j i k n d : Nat}

theorem Need.before_wake (hj : j < size B) (need : Need σ t B d)
    (small : d < wakeAt p f t B (j+1)) : EarlierNeed σ t B j := by
  rcases need with start|⟨k,hk,rfl,test⟩|⟨k,hk,rfl,lack⟩
  · exact .inl start
  · refine .inr (.inl ⟨k,hk,?_,test⟩)
    by_contra! lt
    rw [wakeAt,if_neg hj.ne,scoreAt] at small
    have len : width f t-1 < width f t := by have := width_le (f:=f) (t:=t); omega
    exact (earlier_block lt len).not_ge (le_trans (Nat.le_add_right _ _) small.le)
  refine .inr (.inr ⟨k,?_,lack⟩)
  by_contra! ge
  rcases ge.eq_or_lt with rfl|lt
  · exact (lt_irrefl _ small)
  exact (wake_sorted (Nat.succ_lt_succ lt) (by omega : k+1 < size B+2)).not_ge small.le

variable (C : Certified σ.H) (R : Corr.Fix.Certified σ.H)
  (D : W15.Domains σ.H) (G : W15.Setup σ.H) (returns : W15.Returns σ.H)
  (rnd : σ.Round 1) (ht : t.1.val=1) (hw : t.2.2.val<256)
  (owner : c.owner B.b (256*B.m) B.h B.s = t.2.1.val)
include C R D G returns rnd ht hw owner

theorem missing_before_wake (hj : j < size B)
    (limit : ∀ i, Prefix σ.H t (trace p f t B (actual σ.H t B)) i →
      i < wakeAt p f t B (j+1)) :
    ∃ u : S.Thread, u.1.val=1 ∧ u.2.1.val=t.2.1.val ∧ u.2.2.val/32=t.2.2.val/32 ∧
      EarlierNeed σ u B j := by
  rcases rnd.peers t ht with fin|⟨b,wait⟩
  · have pre := finished_prefix (C.active ht hw B owner) fin
    have lt := (List.getElem?_eq_some_iff.mp (wake_get (p:=p) (f:=f) (t:=t)
      (D:=actual σ.H t B) (extent B σ.H.contract).1 (by omega : j+1 < size B+2))).1
    exact (lt.not_ge (limit _ pre).le).elim
  have span := C.active_span ht rfl hw B owner
  obtain ⟨i,prior,_,pre,stop⟩ := halt span rnd ht wait
  have at_ := limit i pre
  rcases stop with stalled|⟨_,⟨u,hu,hx,same,absent⟩,top,x,hx',inc⟩
  · have need := active_needs C R D G returns rnd ht hw owner stalled
    exact ⟨t,ht,rfl,rfl,need.before_wake hj at_⟩
  obtain ⟨v,hv,vx,vw,l,_,stuck,order⟩ :=
    lag (rows:=fun y => trace p f y B (actual σ.H y B)) rnd
      (x:=t.2.1.val) (w:=t.2.2.val/32)
      (fun y hy yx yw => C.active_span hy yw (by omega) B (owner.trans yx.symm))
      hu hx same (span.lower prior) top absent
  have need := active_needs C R D G returns rnd hv (by omega) (owner.trans vx.symm) stuck
  have bound := W15.before_meet hx' at_
  rw [inc,wake_rank σ.H ht (by omega),if_neg hj.ne] at bound
  refine ⟨v,hv,vx,vw,need.earlier hv vw (by omega) ?_⟩
  rw [if_neg hj.ne]
  exact order.trans (by omega)

theorem missing_lower (hj : j < size B) (lack : ¬Signal σ.H t B j 112 11) :
    ∃ u : S.Thread, u.1.val=1 ∧ u.2.1.val=t.2.1.val ∧ u.2.2.val/32=t.2.2.val/32 ∧
      EarlierNeed σ u B j := by
  apply missing_before_wake C R D G returns rnd ht hw owner hj
  intro i pre
  rw [wakeAt,if_neg hj.ne]
  have width := width_le (f:=f) (t:=t)
  by_contra! past
  exact lack (pre.lower hj (by omega))

theorem missing_upper (hj : j < size B) (won : lead f t = (S.prog.env t).lane)
    (lack : ¬Signal σ.H t B j 128 17) :
    ∃ u : S.Thread, u.1.val=1 ∧ u.2.1.val=t.2.1.val ∧ u.2.2.val/32=t.2.2.val/32 ∧
      EarlierNeed σ u B j := by
  apply missing_before_wake C R D G returns rnd ht hw owner hj
  intro i pre
  rw [wakeAt,if_neg hj.ne,width,if_pos won]
  by_contra! past
  exact lack (pre.upper hj won (by omega))

end Lachesis.FA4SplitContext.Soft
#print axioms Lachesis.FA4SplitContext.Soft.missing_upper
