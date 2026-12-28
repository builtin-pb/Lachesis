import Kernels.FA4SplitContext.SoftOrderArrive
import Kernels.FA4SplitContext.SoftOrderSignals

/-! # A visible outgoing post orders the corresponding lane transfer

The next matrix wait requires a post from this lane (low word), or
from its warp's elected lane (high word). In either case the prefix
before that post includes the actual async wait and before-fence. -/
namespace Lachesis.FA4SplitContext.Soft.Order
open Front Flow Prepare Tile Exec Feed
open Corr.Fix (Block)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {x u j i k l m n r pc pc' : Nat} {t s : S.Thread}
  {st : State} {P : Combine.Path H t (trace p f t B (actual H t B)) st n}
  {e q z d : H.E} {v : Val}

theorem completed_at {store : Bool} {a b : Nat}
    (opp : H.X.ev z = .own t (t,i) 0 (.issue (if store then .tcSt else .tcLd)))
    (edge : H.X.IssueEdge z e) (pt : Combine.Point P i (atBlock p f t B j+a))
    (wait : (trace p f t B (actual H t B))[atBlock p f t B j + m]? =
      some (tensorWait (S.prog.env t) pc store))
    (fence : (trace p f t B (actual H t B))[atBlock p f t B j + r]? =
      some (fenceAt pc' .tcBefore)) (am : a < m) (mr : m<r) (rb : r<b)
    (seen : Combine.Point P l (atBlock p f t B j+b))
    {g k} (post : H.X.ev d=.own t (t,l) k (.acc g)) (plain : H.X.tcgen05 d=false) :
    H.X.BaseCause e d := by
  let base := atBlock p f t B j
  obtain ⟨lb,_,hr,⟨s,y,hs,_,done⟩,reply⟩ :=
    seen.prior (Nat.add_lt_add_left (mr.trans rb) base) wait
  have first : i<P.along.pos (base+m) := by
    have wp : Combine.Point P (P.along.pos (base+m)) (base+m) :=
      .inl ⟨by unfold Combine.Point at seen; unfold base; omega,rfl⟩
    exact (pt.order wp).mpr (Nat.add_lt_add_left am _)
  rcases done with rfl|⟨rfl,bad⟩
  · obtain ⟨w,doneWait⟩ := H.earlier post (.inl lb) (n:=2) (j:=0)
      (z:=.asyncWait (.tc store)) (by rw [ownAt,hr] <;> rfl)
    obtain ⟨lt,_,hf,rfl,_⟩ := seen.prior (Nat.add_lt_add_left rb base) fence
    obtain ⟨u,fe⟩ := H.earlier post (.inl lt) (n:=0) (j:=0) (z:=.fence .tcBefore)
      (by rw [ownAt,hf] <;> rfl)
    have before := Issued.wait_before ⟨edge.2,by rw [asyncOp,opp]⟩ edge.1 doneWait fe
      (H.po opp doneWait (.inl first)) (H.po doneWait fe (.inl (P.along.strict (Nat.add_lt_add_left mr _))))
    have after := path_plain (H.po fe post (.inl lt)) (.inr ⟨_,_,_,fe⟩)
      plain
    obtain ⟨_,reported,path⟩ := before.trans after
    exact reported.reach.path path
  cases bad.symm.trans (Book.succeeded hs reply)

theorem lower_at (F : Frame H) (hu : u<2) (law : (plan H x u).Rules H.X)
    (ok : Combine.Checked P (trace p f t B (actual H t B)).length)
    (lane : Link.Lane x u t) (hj : j<size B) {a m pc store}
    (opp : H.X.ev z=.own t (t,i) 0 (.issue (if store then .tcSt else .tcLd)))
    (edge : H.X.IssueEdge z e) (pt : Combine.Point P i (atBlock p f t B j+a))
    (wait : (trace p f t B (actual H t B))[atBlock p f t B j + m]? =
      some (tensorWait (S.prog.env t) pc store)) (am : a < m) (ml : m<10)
    (lt : j≤k) (got : Received H x u .lower k q) : H.X.BaseCause e q := by
  have hw : t.2.2.val<256 := by have := lane.group;omega
  obtain ⟨s,d,h,eq,⟨l,v,num,st⟩,after⟩ :=
    Route.take_low F hu law got lt (t.2.2.val%128) (by omega)
  have same : s=t := Combine.same_thread (h.launch.trans lane.launch.symm)
    (h.cta.trans lane.cta.symm) (by have := h.group;have := lane.group;omega)
  subst s
  obtain ⟨_,seen⟩ := st.at_position (Link.indexed_update _) ok (Feed.low hw (extent B H.contract).1) num
  exact (completed_at opp edge pt wait (Book.store_fence hj (k:=0) (by decide))
    am ml (by decide) seen st.event (by rw [tcgen05,st.event] <;> rfl)).path after

theorem take_high (F : Frame H) (hu : u<2) (law : (plan H x u).Rules H.X)
    (got : Received H x u .upper k q) (lt : j≤k) (d : Nat) (hd : d<4) :
    ∃ s : S.Thread, ∃ e, Link.Lane x u s ∧ d=s.2.2.val/32%4 ∧
      lead f s=(S.prog.env s).lane ∧ Post H s 128 j e ∧ H.X.BasePath e q := by
  have wait : Take H x u (k+1) q .upper := .matrix (by nofun) rfl got
  obtain ⟨e,offer,_,_⟩ := ((law.good H.ok q).wait (w:=.upper) (m:=k+1) wait).reached j
    (Nat.lt_succ_of_le lt) d (by rw [Feed.Port.slots]; exact hd)
  change Feed.Offer _ _ _ _ _ _ _ at offer
  cases offer with
  | @high s h eq won post =>
    have sync := carried F hu law (.high h rfl won post) wait (Nat.lt_succ_of_le lt)
    refine ⟨s,e,h,eq,won,post,sync.base ?_ ?_⟩
    · obtain ⟨_,_,_,E⟩ := post
      exact not_restrictedFence_acc E.event
    obtain ⟨_,_,_,_,_,W⟩ := got
    exact not_restrictedFence_acc W.event

end Lachesis.FA4SplitContext.Soft.Order
#print axioms Lachesis.FA4SplitContext.Soft.Order.lower_at
