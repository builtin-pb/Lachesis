import Kernels.FA4SplitContext.SoftOrderPeer
import Kernels.FA4SplitContext.SoftOrderIn
import Kernels.FA4SplitContext.SoftOrderProduct

/-! # The interval of a lane's individual cell transfer

The incoming end is the score-generation commit. The outgoing end
is the next matrix use after an appropriate low or high wait. No
assumption that the lane itself has reached its post is needed. -/
namespace Lachesis.FA4SplitContext.Soft.Order
open Front Flow Prepare Tile Exec Feed
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {x u j i k r n col : Nat} {t : S.Thread}
  {st : State} {P : Combine.Path H t (trace p f t B (actual H t B)) st n}
  {e q z d : H.E}

def Slice (H : History c S p f a) (x u col : Nat) (e : H.E) :=
  ∃ j hi s, (hi=true → 48≤col%64) ∧ Commit H x u j s ∧ H.X.BasePath s e ∧
    ∀ ⦃k q⦄, j≤k → Received H x u (Route.port hi) k q → H.X.BaseCause e q

theorem compare (A : Route.Window H x u col e) (B : Slice H x u col q) :
    H.X.BaseCause e q ∨ H.X.BaseCause q e := by
  obtain ⟨j,hi,s,bound,post,first,later⟩ := B
  rcases A hi bound post with done|⟨_,_,lt,got,last⟩
  · exact .inl (done.reach.path first)
  exact .inr ((later lt got).path last)

theorem before_at (F : Frame H) (hu : u<2) (law : (plan H x u).Rules H.X)
    (lane : Link.Lane x u t) (hj : j<size B) {op : AsyncOp}
    (opp : H.X.ev z=.own t (t,i) 0 (.issue op))
    (tensor : op=.tcLd ∨ op=.tcSt)
    (edge : H.X.IssueEdge z e) (pt : Combine.Point P i (atBlock p f t B j+r))
    (late : (if j=0 then 2 else 1)<r) :
    ∃ s, Commit H x u j s ∧ H.X.BasePath s e := by
  have hw : t.2.2.val<256 := by have := lane.group;omega
  have le : scoreAt p f t B j < atBlock p f t B j+r := by unfold scoreAt; split_ifs at * <;> omega
  obtain ⟨lt,_,hr,⟨b,v,rfl⟩,_⟩ := pt.prior le (read_input hj)
  rw [wake_parity] at hr
  obtain ⟨q,W⟩ := Link.earlier_stage (k:=1) (fp:=event t 96) (op:=Link.listen (j+1) v)
    opp (.inl lt) hr rfl
  have heard : Heard H t j q :=
    ⟨_,v,(Feed.scores hw (extent B H.contract).1).number hj (Link.prior_step pt le),W⟩
  obtain ⟨s,post,first⟩ := Route.got_score F hu law lane heard
  obtain ⟨lt',_,hf,rfl,_⟩ := pt.prior (Nat.add_lt_add_left late _) (Book.after_site hj)
  obtain ⟨y,fe⟩ := H.earlier opp (.inl lt') (n:=0) (j:=0) (z:=.fence .tcAfter)
    (by rw [ownAt,hf] <;> rfl)
  have last := path_after fe (H.po W.event fe (.inl (P.along.strict
    (by unfold scoreAt; split <;> omega)))) (H.po fe opp (.inl lt'))
    (by rcases tensor with rfl|rfl <;> rw [tcgen05,opp] <;> rfl)
    (Exec.not_allocator (by rw [tcgen05,W.event] <;> rfl))
  exact ⟨s,post,first.trans (last.trans edge.base)⟩

theorem loaded_slice (F : Frame H) (hu : u<2) (law : (plan H x u).Rules H.X)
    (ok : Combine.Checked P (trace p f t B (actual H t B)).length)
    (lane : Link.Lane x u t) (hj : j<size B) (hk : k<2)
    (opp : H.X.ev z=.own t (t,i) 0 (.issue .tcLd))
    (edge : H.X.IssueEdge z e) (pt : Combine.Point P i (atBlock p f t B j+sourceIndex j k)) :
    Slice H x u col e := by
  obtain ⟨s,post,first⟩ := before_at F hu law lane hj opp (.inl rfl) edge pt
    (by unfold sourceIndex;split <;> omega)
  refine ⟨j,false,s,by nofun,post,first,?_⟩
  intro l b lt got
  exact lower_at F hu law ok lane hj (store:=false) opp edge pt (Book.load_wait hj)
    (by unfold sourceIndex;split <;> omega) (by decide) lt got

theorem stored_slice (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (C : Soft.Certified H) (N : Numeric H) (U : H.Units)
    (hu : u<2) (law : (plan H x u).Rules H.X)
    (owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val)
    (ok : Combine.Checked P (trace p f t B (actual H t B)).length)
    (lane : Link.Lane x u t) (hj : j<size B) (hk : k<2)
    (high : k=1 → 48≤col%64)
    (opp : H.X.ev z=.own t (t,i) 0 (.issue .tcSt))
    (edge : H.X.IssueEdge z e) (pt : Combine.Point P i (atBlock p f t B j+storeIndex k)) :
    Slice H x u col e := by
  obtain ⟨s,post,first⟩ := before_at F hu law lane hj opp (.inr rfl) edge pt
    (by unfold storeIndex;split <;> omega)
  interval_cases k
  · refine ⟨j,false,s,by nofun,post,first,?_⟩
    intro l b lt got
    exact lower_at F hu law ok lane hj (store:=true) opp edge pt (Book.store_wait hj hk)
      (by decide) (by decide) lt got
  refine ⟨j,true,s,fun _ => high rfl,post,first,?_⟩
  intro l b lt got
  exact upper_at F D G R C N U hu law owner ok lane hj opp edge pt lt got

end Lachesis.FA4SplitContext.Soft.Order
#print axioms Lachesis.FA4SplitContext.Soft.Order.stored_slice
