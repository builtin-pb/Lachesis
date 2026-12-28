import Kernels.FA4SplitContext.SoftCorrNums
import Kernels.FA4SplitContext.SoftEarlier
import Kernels.FA4SplitContext.SoftRegion

/-! # A correction return is after its named wait

Every correction lane participates twice per iteration. Its indices
depend on the votes, but the interleaving for a fixed half does not.
-/

namespace Lachesis.FA4SplitContext.Soft.Link
open Front Flow Prepare Tile Combine
open Dispatch (Location Record)
open Corr.Fix (Block turns FitsRun Handshake)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t : S.Thread}
  {z : State} {n i j k m u x d : Nat} {g : Fin 4} {e : H.E} {v : Val}
  {P : Path H t (B.itinerary H t) z n}

theorem live_partner (C : Corr.Fix.Certified H) (ht : t.1.val=1) (hw : t.2.2.val/128=2)
    (hu : u<2) {r : Record} {y : Ev Location} {mode : Bool}
    (ev : H.X.ev e = .own t (t,i) k y) (hr : (H.runs t)[i]? = some r)
    (hit : Handshake t r u mode) : t.2.1.val < c.tickets c.batch := by
  by_contra! ended
  obtain ⟨_,P,ok⟩ := C.idle ht hw ended
  have nonempty : r ≠ ⟨[],[]⟩ := by
    intro eq
    subst r
    cases hit <;> simp at *
  obtain ⟨_,x,_,hx,sh⟩ := at_record ok ev hr nonempty
  exact Corr.Fix.quiet_idle hw x (List.mem_of_getElem? hx) hu sh hit

theorem earlier_slot (ht : t.1.val=1) (hw : t.2.2.val/128=2) (hu : u<2)
    {y : Ev Location} (ev : H.X.ev e = .own t (t,i) k y)
    (pt : Point P i j) (hm : m < turns c B.b B.s+2) (lt : B.slotAt H t m u < j) :
    ∃ q, accepted H t.2.1.val u (sub t) (m+1) q ∧ H.X.Before q e := by
  obtain ⟨le,r,hr,shape,reply⟩ := pt.prior lt (B.slot_get H t hm hu)
  obtain ⟨s,V,_,_,rfl⟩ := Prepare.named_done shape reply
  rw [row_id ht] at hr
  obtain ⟨w,W⟩ := earlier_stage (k:=2) (fp:=[row t.2.1.val u (sub t)]) (op:=bar (V.own 2))
    ev (.inl le) hr rfl
  obtain ⟨q,Q⟩ := earlier_stage (k:=3) (fp:=[row t.2.1.val u (sub t)]) (op:=check (V.own 2) (V.own 3))
    ev (.inl le) hr rfl
  have num := (slots ht hw hu).number hm (prior_step pt lt)
  exact ⟨q,⟨t,_,w,_,_,⟨ht,rfl,hw⟩,rfl,congrArg Nat.succ num,W,Q⟩,earlier_wait ev le Q⟩

theorem corr_order (C : Corr.Fix.Certified H) (hu : u<2)
    (h : arrives H x u g (m+1) d e) (big : 32 ≤ d) :
    ∃ q, accepted H x u g (m+1) q ∧ H.X.Before q e := by
  obtain ⟨t,i,v,who,rfl,rfl,num,W⟩ := h
  have lane : Lane x 2 t := by
    rcases who with h|h
    · unfold seat at big
      rw [if_neg (h.group.trans_ne (by omega))] at big
      omega
    exact h
  obtain ⟨ht,rfl,hw⟩ := lane
  obtain ⟨r,hr,one⟩ := Option.bind_eq_some_iff.mp W.single
  have live := live_partner C ht hw hu W.event hr (.named _ v one)
  obtain ⟨B,owner⟩ := live_block H live
  obtain ⟨s,P,ok⟩ := C.active ht hw B owner
  obtain ⟨bound,pt⟩ := W.at_position (indexed_bar _) ok (slots ht hw hu) num
  exact earlier_slot ht hw hu W.event pt (by omega) (slot_sorted hu (Nat.lt_succ_self m) bound)

theorem sent_order (C : Corr.Fix.Certified H) (hu : u<2)
    (h : returned H x u m d e) :
    ∃ g : Fin 4, g.val=d/32 ∧ ∃ q, accepted H x u g (m+1) q ∧ H.X.Before q e := by
  obtain ⟨t,i,v,⟨ht,rfl,hw⟩,rfl,num,W⟩ := h
  obtain ⟨r,hr,one⟩ := Option.bind_eq_some_iff.mp W.single
  have live := live_partner C ht hw hu W.event hr (.sent v one)
  obtain ⟨B,owner⟩ := live_block H live
  obtain ⟨s,P,ok⟩ := C.active ht hw B owner
  obtain ⟨bound,pt⟩ := W.at_position (indexed_update _) ok (returns hw hu) num
  exact ⟨sub t,by unfold sub; dsimp; omega,
    earlier_slot ht hw hu W.event pt bound (B.slot_lt_ack H t bound hu)⟩

end Lachesis.FA4SplitContext.Soft.Link

#print axioms Lachesis.FA4SplitContext.Soft.Link.sent_order
