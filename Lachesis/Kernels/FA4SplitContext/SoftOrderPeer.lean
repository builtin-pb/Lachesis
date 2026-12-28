import Kernels.FA4SplitContext.SoftOrderWaitPrefix

/-! # Upper probability stores in a stopped execution
Trace back from the observed high word to the elected lane, then back
from its warp barrier to this particular row's release. -/
namespace Lachesis.FA4SplitContext.Soft.Order
open Front Flow Prepare Tile Exec Feed
open Corr.Fix (Block)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {x u j i k l m n : Nat} {t s : S.Thread}
  {st : State} {P : Combine.Path H t (trace p f t B (actual H t B)) st n}
  {e q z d : H.E}

private theorem elected_wait (C : Soft.Certified H)
    (ht : t.1.val=1) (hw : t.2.2.val<256)
    (owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val)
    (hj : j<size B) (won : lead f t=(S.prog.env t).lane)
    (post : Post H t 128 j d) :
    ∃ w l v, H.X.ev w = .own t (t,l) 1
      (.acc ⟨[(S.prog.env t).meet full (ordinal t B j+8)],
        .read (.strong .acquire .cta) (.wait (.reached 32)) v⟩) ∧ H.X.BasePath w d := by
  obtain ⟨_,P,ok⟩ := C.active ht hw B owner
  obtain ⟨_,v,num,D⟩ := post
  obtain ⟨_,here⟩ := D.at_position (Link.indexed_update _) ok (Feed.high hw (extent B H.contract).1 won) num
  obtain ⟨lt,_,hr,⟨s,y,hs,hm,accepted⟩,reply⟩ := here.prior
    (Nat.add_lt_add_left (by decide : 15<17) _) (Book.warp_site hj)
  rcases accepted with rfl|⟨rfl,bad⟩
  · rw [Book.warp_rank H ht hj] at hm
    rw [syncEvs,meetEv] at hr
    simp only [hm,(Tile.units H ht).1] at hr
    obtain ⟨w,ev⟩ := H.earlier D.event (.inl lt) (n:=1) (j:=0)
      (z:=.acc ⟨[(S.prog.env t).meet full (ordinal t B j+8)],
        .read (.strong .acquire .cta) (.wait (.reached 32)) (y.own 1)⟩) (by rw [ownAt,hr] <;> rfl)
    exact ⟨w,_,_,ev,path_plain (H.po ev D.event (.inl lt))
      (.inl (by rw [tcgen05,ev] <;> rfl)) (by rw [tcgen05,D.event] <;> rfl)⟩
  cases bad.symm.trans (Book.succeeded hs reply)

set_option maxHeartbeats 720000 in
theorem upper_at (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (C : Soft.Certified H) (N : Numeric H) (U : H.Units)
    (hu : u<2) (law : (plan H x u).Rules H.X)
    (owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val)
    (ok : Combine.Checked P (trace p f t B (actual H t B)).length)
    (lane : Link.Lane x u t) (hj : j<size B)
    (opp : H.X.ev z=.own t (t,i) 0 (.issue .tcSt))
    (edge : H.X.IssueEdge z e) (pt : Combine.Point P i (atBlock p f t B j+12))
    (lt : j≤k) (got : Received H x u .upper k q) : H.X.BaseCause e q := by
  obtain ⟨s,d,h,eq,won,post,after⟩ := take_high F hu law got lt (t.2.2.val/32%4) (by omega)
  have hw : s.2.2.val<256 := by have := h.group;omega
  have group : s.2.2.val/32=t.2.2.val/32 := by have := h.group;have := lane.group;omega
  obtain ⟨b,l,v,wait,out⟩ :=
    elected_wait C h.launch hw ((owner.trans lane.cta).trans h.cta.symm) hj won post
  obtain ⟨r,a,m,k,sm,y,o,ins,hr,hrx,hrw,ix,arr,mark⟩ :=
    W15.lane_joined H h.launch wait (S.prog.env t).lane
  have same : r=t := by
    have num := congrArg Fin.val ix
    rw [Tile.lane,Tile.lane] at num
    exact Combine.same_thread ((hr.trans h.launch).trans lane.launch.symm)
      ((hrx.trans h.cta).trans lane.cta.symm) (by omega)
  subst r
  have loc : (S.prog.env s).meet full (ordinal s B j+8) =
      (S.prog.env t).meet full (ordinal t B j+8) := by
    rw [History.meet,History.meet,h.launch,lane.launch,h.cta,lane.cta,ordinal,ordinal,group]
  rw [loc] at arr mark wait
  obtain ⟨sent,rfl⟩ := peer_sent F D G R N U ok lane.launch owner hj arr mark
  have start := completed_at (store:=true) opp edge pt (Book.store_wait hj (k:=1) (by decide))
    (Book.store_fence hj (k:=1) (by decide)) (by decide) (by decide) (by decide) sent arr
    (by rw [tcgen05,arr] <;> rfl)
  rw [History.meet,lane.launch,lane.cta] at arr wait mark
  have first : W15.Early H x (t.2.2.val/32) (ordinal t B j+8) a :=
    ⟨t,m,k,_,_,o,ins,arr,lane.launch,lane.cta,rfl,mark⟩
  have strong := MorallyStrong.of_cta arr wait
    (by rw [ctaOf_own arr,ctaOf_own wait,H.cta_location,H.cta_location,lane.launch,h.launch,lane.cta,h.cta])
    rfl rfl
  have sync := warp_order first wait strong (by rw [rel,acc?,arr] <;> rfl)
  exact start.path ((sync.base (not_restrictedFence_acc arr)
    (not_restrictedFence_acc wait)).trans (out.trans after))

end Lachesis.FA4SplitContext.Soft.Order
#print axioms Lachesis.FA4SplitContext.Soft.Order.upper_at
