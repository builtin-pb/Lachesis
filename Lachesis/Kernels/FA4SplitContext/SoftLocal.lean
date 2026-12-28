import Kernels.FA4SplitContext.SoftOnly
import Kernels.FA4SplitContext.SoftRegion
import Kernels.FA4SplitContext.SoftEarlier

/-! # The named arrival is after the previous correction return -/

namespace Lachesis.FA4SplitContext.Soft.Link
open Front Flow Prepare Tile Combine
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t : S.Thread} {D : Transcript}
  {z : State} {n i j k m u x d : Nat} {g : Fin 4} {e : H.E} {v : Val}
  {P : Path H t (trace p f t B D) z n}

theorem wake_standby (hw : t.2.2.val < 256) :
    Numbers (standby c p f t) 1 (bell t.2.1.val (stage t.2.2.val))
      (fun _ => (initialScan c p f t).length) 1 where
  sorted {_ _} a b := by omega
  placed {_} _ := by
    refine ⟨wake t 3316 0,?_,?_⟩
    · rw [standby,List.getElem?_append_right le_rfl,Nat.sub_self]
      rfl
    rintro _ _ ⟨_,w,rfl⟩ _
    exact count_wake (op:=listen 0 w) rfl
  only {_ _ _ _} h shape use := by
    obtain ⟨op,_,raw⟩ := marked use
    exact ⟨0,by decide,(standby_only h shape (.wake _ _ op (inside hw) raw)).1⟩

theorem gate_live (C : Certified H) (ht : t.1.val=1) (hw : t.2.2.val < 256)
    {l : Location} (q : Stage H t i 2 [l] (bar v) e) :
    t.2.1.val < c.tickets c.batch := by
  by_contra! ended
  obtain ⟨_,_,ok⟩ := C.idle ht hw ended
  obtain ⟨_,_,_,_,hx,_,sh,raw⟩ := q.at_record ok
  cases (standby_only hx sh (.named _ v raw)).2

theorem prior_wake (ht : t.1.val=1) (hw : t.2.2.val < 256)
    {y : Ev Location} (ev : H.X.ev e = .own t (t,i) k y)
    (pt : Point P i j) (hj : m < size B+2) (lt : wakeAt p f t B m < j) :
    ∃ q, resumed H t.2.1.val (stage t.2.2.val) m q ∧ H.X.po q e ∧ H.X.Before q e := by
  have pos := (extent B H.contract).1
  obtain ⟨le,r,hr,shape,_⟩ := pt.prior lt (wake_get pos hj)
  obtain ⟨w,v,rfl⟩ := shape
  have one : (some [Ev.acc (L:=Location) ⟨event t 208,listen m v⟩]) =
      some [.acc ⟨bell t.2.1.val (stage t.2.2.val),listen m v⟩] := rfl
  obtain ⟨q,Q⟩ := earlier_stage (k:=1) ev (.inl le) hr one
  have num := (wakes hw pos).number hj (prior_step pt lt)
  exact ⟨q,⟨t,_,v,⟨ht,rfl,rfl⟩,num,Q⟩,H.po Q.event ev (.inl le),earlier_wait ev le Q⟩

theorem soft_order (C : Certified H) (hu : u<2)
    (h : arrives H x u g (m+1) d e) (small : d<32) :
    ∃ q, resumed H x u (m+1) q ∧ H.X.Before q e := by
  obtain ⟨t,i,v,who,rfl,rfl,num,W⟩ := h
  unfold seat at small
  have lane : Lane x u t := by
    rcases who with h|h
    · exact h
    rw [if_pos h.group] at small
    omega
  obtain ⟨ht,rfl,rfl⟩ := lane
  have hw : t.2.2.val < 256 := by omega
  obtain ⟨B,owner⟩ := live_block H (gate_live C ht hw W)
  obtain ⟨s,P,ok⟩ := C.active ht hw B owner
  obtain ⟨bound,pt⟩ := W.at_position (indexed_bar _) ok (gates ht hw (extent B H.contract).1) num
  obtain ⟨q,wait,_,edge⟩ := prior_wake ht hw W.event pt (by omega) (wake_lt_gate bound)
  exact ⟨q,wait,edge⟩

theorem floor_order (C : Certified H) (hu : u<2)
    (h : resumed H x u (m+2) e) :
    ∃ q, resumed H x u (m+1) q ∧ H.X.po q e := by
  obtain ⟨t,i,v,⟨ht,rfl,rfl⟩,num,W⟩ := h
  have hw : t.2.2.val < 256 := by omega
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|ended
  · obtain ⟨B,owner⟩ := live_block H live
    obtain ⟨s,P,ok⟩ := C.active ht hw B owner
    obtain ⟨bound,pt⟩ := W.at_position rfl ok (wakes hw (extent B H.contract).1) num
    obtain ⟨q,wait,edge,_⟩ := prior_wake ht hw W.event pt (m:=m+1) (by omega)
      (wake_sorted (Nat.lt_succ_self _) bound)
    exact ⟨q,wait,edge⟩
  obtain ⟨s,P,ok⟩ := C.idle ht hw ended
  have := (W.at_position rfl ok (wake_standby hw) num).1
  omega

end Lachesis.FA4SplitContext.Soft.Link

#print axioms Lachesis.FA4SplitContext.Soft.Link.soft_order
#print axioms Lachesis.FA4SplitContext.Soft.Link.floor_order
