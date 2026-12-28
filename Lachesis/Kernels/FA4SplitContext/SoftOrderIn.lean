import Kernels.FA4SplitContext.SoftFeedSync
import Kernels.FA4SplitContext.SoftOrderBook
import Kernels.FA4SplitContext.CorrChainOrder

/-! # What a received score orders

The score commit follows the entire dot product and all earlier PV reads.
The acquired generation and the explicit after-fence precede both lane
loads and both later stores. -/
namespace Lachesis.FA4SplitContext.Soft.Order.Book
open Front Flow Prepare Tile Exec Tile.Matrix
open Corr.Fix (Block)
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {x u j i k d : Nat} {t : S.Thread}
  {g : Groups H} {A : Book H B x u} {h : Link.Lane x u t} {e r w : H.E}

theorem after_site (hj : j<size B) {D : Transcript} :
    (trace p f t B D)[atBlock p f t B j+(if j=0 then 2 else 1)]? =
      some (fenceAt (if j=0 then 2406 else 2966) .tcAfter) := by
  apply in_turn hj
  cases j <;> rfl

theorem At.after {op : AsyncOp} (site : A.At h j i op r)
    (hj : j<size B) (later : (if j=0 then 2 else 1) < i)
    (tensor : op=.tcLd ∨ op=.tcSt)
    (posted : Feed.Commit H x u j e) (done : H.X.CompletedBy w e) : H.X.BaseCause w r := by
  let P := A.script h
  obtain ⟨z,iss,edge⟩ := site
  obtain ⟨_,hr,⟨b,v,rfl⟩,_⟩ := P.visit (read_input hj)
  rw [wake_parity] at hr
  obtain ⟨q,W⟩ := Link.present_stage (k:=1) (fp:=event t 96) (op:=Link.listen (j+1) v)
    (A.present t) hr rfl
  have heard : Feed.Heard H t j q :=
    ⟨_,v,(Feed.scores (A.bound h) (extent B H.contract).1).along P hj,W⟩
  have sync := Feed.carried A.frame A.small A.law (.commit rfl posted)
    (.soft h rfl heard) (Nat.lt_succ_self _)
  obtain ⟨_,_,_,_,_,_,_,E⟩ := posted
  have no : ¬H.X.IsRestrictedFence e := by
    rintro ⟨_,_,_,_,bad⟩; cases E.event.symm.trans bad
  have first := sync.base no (not_restrictedFence_acc W.event)
  obtain ⟨_,hf,sh,_⟩ := P.visit (after_site hj)
  obtain ⟨y,fe⟩ := (show H.Present t from A.present t) (i:=P.pos (atBlock p f t B j+(if j=0 then 2 else 1)))
    (k:=0) (j:=0) (x:=.fence .tcAfter) (by rw [ownAt,hf,sh] <;> rfl)
  have last := path_after fe (H.po W.event fe (.inl (P.strict
    (by split <;> omega)))) (H.po fe iss (.inl (P.strict (Nat.add_lt_add_left later _))))
    (by rcases tensor with rfl|rfl <;> rw [tcgen05,iss] <;> rfl)
    (Exec.not_allocator (by rw [tcgen05,W.event] <;> rfl))
  exact ReportedTo.base ⟨e,done,first.trans last⟩ edge.1 edge.2

theorem At.score {op : AsyncOp} (site : A.At h j i op r)
    (hj : j<size B) (later : (if j=0 then 2 else 1) < i)
    (tensor : op=.tcLd ∨ op=.tcSt) (M : Recorded H B x u g)
    (hk : k ≤ j) (hd : d<12)
    (edge : H.X.IssueEdge (g.qk k d).issue w) : H.X.BaseCause w r := by
  obtain ⟨e,b,sent,who,po,_⟩ := M.posted j hj
  have prod := M.score k (hk.trans_lt hj) d hd
  refine site.after hj later tensor sent (prod.reported edge sent who ?_)
  rcases hk.eq_or_lt with rfl|lt
  · exact po d hd
  exact H.graph.po_trans (M.scoreOrder k (lt.trans hj) d hd j hj d hd (by omega)) (po d hd)

theorem Store.after_pv (s : A.Store h j i r)
    (hj : j<size B) (M : Recorded H B x u g) (hk : k<j) (hd : d<4) :
    H.X.BaseCause (g.pv k d).left r := by
  obtain ⟨e,b,sent,who,_,po⟩ := M.posted j hj
  have prod := M.value k (hk.trans hj) d hd
  have prob := M.probability k (hk.trans hj) d hd
  refine s.at_site.after hj (by unfold storeIndex; split <;> omega) (.inr rfl) sent
    (prod.reported ?_ sent who (po k hk d hd))
  exact ⟨by rw [obj,acc?,prob] <;> rfl,by rw [issueOf,prob]⟩

end Lachesis.FA4SplitContext.Soft.Order.Book
