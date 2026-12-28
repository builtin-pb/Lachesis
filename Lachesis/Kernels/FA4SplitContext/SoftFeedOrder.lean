import Kernels.FA4SplitContext.SoftFeedPosts
import Kernels.FA4SplitContext.SoftNeed

/-! # Every notification follows the corresponding score test

A waiting lane has not notified the matrix warp about the same tile.
This last property rules out a parity wrap at a pending test. -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Prepare Tile Link Exec
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c}
  {j i k u d n tx m o : Nat} {v : Val} {e : H.E} {r : Record}
  {z : State} {P : Combine.Path H t (trace p f t B (actual H t B)) z n}

theorem prior_score (hw : t.2.2.val<256) {y : Ev Location}
    (ev : H.X.ev e = .own t (t,i) k y)
    (pt : Combine.Point P i d) (hj : j<size B)
    (lt : scoreAt p f t B j < d) :
    ∃ l < i, ∃ q v, sequence H t 1 (event t 96) l = j ∧
      Stage H t l 1 (event t 96) (listen (j+1) v) q := by
  have pos := (extent B H.contract).1
  obtain ⟨le,r,hr,shape,_⟩ := pt.prior lt (read_input hj)
  obtain ⟨w,v,rfl⟩ := shape
  rw [wake_parity] at hr
  obtain ⟨q,Q⟩ := earlier_stage (k:=1) (fp:=event t 96) (op:=listen (j+1) v)
    ev (.inl le) hr rfl
  exact ⟨_,le,q,v,(scores hw pos).number hj (prior_step pt lt),Q⟩

def Probability (f : Launched) (t : S.Thread) (o k : Nat) :=
  (o=112 ∧ k=11) ∨ (o=128 ∧ k=17 ∧ lead f t=(S.prog.env t).lane)

theorem Probability.numbers (which : Probability f t o k) (hw : t.2.2.val<256)
    (pos : 0 < size B) {D : Transcript} :
    Numbers (trace p f t B D) 0 (event t o) (fun j => atBlock p f t B j+k) (size B) := by
  rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl,won⟩
  · exact low hw pos
  exact high hw pos won

theorem Probability.later (which : Probability f t o k) :
    scoreAt p f t B j < atBlock p f t B j+k := by
  unfold scoreAt
  rcases which with ⟨_,rfl⟩|⟨_,rfl,_⟩ <;> split <;> omega

theorem Post.live (C : Certified H) (ht : t.1.val=1) (hw : t.2.2.val<256)
    (which : Probability f t o k) (sent : Post H t o j e) :
    t.2.1.val < c.tickets c.batch := by
  by_contra! ended
  obtain ⟨_,_,ok⟩ := C.idle ht hw ended
  obtain ⟨i,v,_,st⟩ := sent
  obtain ⟨_,_,_,_,hx,_,hs,raw⟩ := st.at_record ok
  have small : flag t.2.2.val o ≤ 136 := by
    unfold flag stage
    rcases which with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  exact standby_clear _ (List.mem_of_getElem? hx) hs (.signal _ _ 1 0 v small raw)

theorem Post.earlier (C : Certified H) (ht : t.1.val=1) (hw : t.2.2.val<256)
    (which : Probability f t o k) (sent : Post H t o j e) :
    ∃ q, Heard H t j q ∧ H.X.po q e ∧ H.X.Before q e := by
  obtain ⟨B,owner⟩ := live_block H (sent.live C ht hw which)
  obtain ⟨_,P,ok⟩ := C.active ht hw B owner
  obtain ⟨i,v,num,st⟩ := sent
  have pos := (extent B H.contract).1
  obtain ⟨bound,pt⟩ := st.at_position (indexed_update _) ok (which.numbers hw pos) num
  obtain ⟨l,le,q,w,idx,Q⟩ := prior_score hw st.event pt bound which.later
  exact ⟨q,⟨l,w,idx,Q⟩,H.po Q.event st.event (.inl le),earlier_wait st.event le Q⟩

theorem Heard.previous (C : Certified H) (ht : t.1.val=1) (hw : t.2.2.val<256)
    (heard : Heard H t (j+1) e) : ∃ q, Heard H t j q ∧ H.X.po q e := by
  obtain ⟨i,v,num,st⟩ := heard
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  · obtain ⟨B,owner⟩ := live_block H live
    obtain ⟨_,P,ok⟩ := C.active ht hw B owner
    have N := scores (D:=actual H t B) (p:=p) (f:=f) hw (extent B H.contract).1
    obtain ⟨bound,pt⟩ := st.at_position rfl ok N num
    obtain ⟨l,le,q,w,idx,Q⟩ := prior_score hw st.event pt (by omega)
      (N.sorted (Nat.lt_succ_self j) bound)
    exact ⟨q,⟨l,w,idx,Q⟩,H.po Q.event st.event (.inl le)⟩
  obtain ⟨_,_,ok⟩ := C.idle ht hw idle
  obtain ⟨_,_,_,_,hx,_,hs,raw⟩ := st.at_record ok
  exact (standby_clear _ (List.mem_of_getElem? hx) hs
    (.score _ (stage t.2.2.val) _ (by unfold stage; omega) raw)).elim

theorem absent {σ : Stall c S p f a} (C : Certified σ.H)
    (ht : t.1.val=1) (hw : t.2.2.val<256)
    (which : Probability f t o k) (hj : j<size B)
    (pending : AwaitingScore σ t (trace p f t B (actual σ.H t B)) (scoreAt p f t B j) j) :
    ¬ ∃ e, Post σ.H t o j e := by
  rintro ⟨e,sent⟩
  obtain ⟨_,_,P,i,b,pt,wait,v,y,ev,_⟩ := pending
  have pos := (extent B σ.H.contract).1
  have num := (scores hw pos).number hj pt
  obtain ⟨A,owner⟩ := live_block σ.H (sent.live C ht hw which)
  obtain ⟨_,Q,ok⟩ := C.active ht hw A owner
  obtain ⟨a,u,idx,st⟩ := sent
  obtain ⟨bound,at_⟩ :=
    st.at_position (indexed_update _) ok (which.numbers hw (extent A σ.H.contract).1) idx
  obtain ⟨l,le,q,w,number,heard⟩ := prior_score hw st.event at_ bound which.later
  have before : i<a := by
    by_contra! later
    exact (heard.earlier rfl (le.trans_le later)).ne (number.trans num.symm)
  obtain ⟨_,_,_,_,ro,_⟩ := σ.hx.upTo
  have later := Prog.po_own ro ev (σ.hp.own_iff.mp st.event) (.inl before)
  exact wait.1.1 (σ.hang.before (fun _ _ _ => σ.hx.upTo.po_trans) _ _ e.property later)

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.absent
