import Kernels.FA4SplitContext.SoftLaw
import Kernels.FA4SplitContext.SoftLocal
import Kernels.FA4SplitContext.SoftPartner
import Kernels.FA4SplitContext.SoftNamed
import Kernels.FA4SplitContext.SoftBarStage
import Kernels.FA4SplitContext.CorrNamedOwner

/-! # Every access on the eight handoff IDs belongs to its lane -/

namespace Lachesis.FA4SplitContext.Soft.Link
open Front Flow Prepare Exec Ring2
open Dispatch (Location Record)
open Corr.Fix (Block turns)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x u : Nat} {g : Fin 4}

theorem ordered (C : Certified H) (R : Corr.Fix.Certified H) (x : Nat) (hu : u<2) :
    Order H x u where
  half := hu
  soft {_ _ _ _} h small := soft_order C hu h small
  corr {_ _ _ _} h big := corr_order R hu h big
  sent {_ _ _} h := sent_order R hu h
  floor {_ _} h := floor_order C hu h

theorem confined (F : Frame H) (C : Certified H) (R : Corr.Fix.Certified H) (hu : u<2) :
    Confined H x u g := by
  intro e ni hit
  have lo : 3 ≤ (id u g).val := by dsimp only [id]; split <;> omega
  have hi : (id u g).val ≤ 10 := by dsimp only [id]; split <;> omega
  obtain ⟨t,i,k,y,ht,rfl,hw,ev⟩ := Corr.Fix.namedOwner F lo hi ni hit
  obtain ⟨_,j,eq,hr⟩ := H.own ev
  cases eq
  obtain ⟨r,hr,hk⟩ := Option.bind_eq_some_iff.mp hr
  rw [In,fp_own ev] at hit
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone
    (some 1,.bar t.2.1.val (id u g)) := inferInstance
  have raw : row t.2.1.val u g ∈ y.fp := lone.mem.mp hit
  obtain ⟨v,at_⟩ := Corr.Fix.namedRecord F ht lo ev hr hk raw
  have used : r ≠ ⟨[],[]⟩ := by rintro rfl; simp at at_
  rcases lt_or_ge t.2.2.val 256 with soft|corr
  · have live : t.2.1.val < c.tickets c.batch := by
      by_contra! ended
      obtain ⟨_,_,ok⟩ := C.idle ht soft ended
      obtain ⟨_,_,_,hx,shape⟩ := at_record ok ev hr used
      cases (standby_only hx shape (.named _ v at_)).2
    obtain ⟨B,owner⟩ := live_block H live
    obtain ⟨_,P,ok⟩ := C.active ht soft B owner
    obtain ⟨d,z,pt,hz,shape⟩ := at_record ok ev hr used
    have pos := (extent B H.contract).1
    rcases marker_only soft pos hz shape (.named _ v at_) with ⟨_,m,hm,rfl⟩|bad
    · have first := gate_get (p:=p) (f:=f) (t:=t) (D:=actual H t B) pos hm
      cases Option.some.inj (first.symm.trans hz)
      obtain ⟨rfl,rfl⟩ := row_same hu (inside soft) (marker_slot ht (halt:=false) shape at_)
      rcases bar_stage ht ev hr hk raw (halt:=false) shape at_ with W|bad
      · exact .inl ⟨_,_,t,i,v,.inl ⟨ht,rfl,rfl⟩,rfl,rfl,rfl,W⟩
      cases bad.1
    cases bad.1
  have warp : t.2.2.val/128=2 := by omega
  have live := live_partner R ht warp hu ev hr (.named _ v at_)
  obtain ⟨B,owner⟩ := live_block H live
  obtain ⟨_,P,ok⟩ := R.active ht warp B owner
  obtain ⟨d,z,pt,hz,shape⟩ := at_record ok ev hr used
  obtain ⟨m,hm,same⟩ := B.handshake_only H t warp hu hz shape (.named _ v at_)
  change d = B.slotAt H t m u at same
  subst d
  cases Option.some.inj ((B.slot_get H t hm hu).symm.trans hz)
  have eq := marker_slot ht shape at_
  obtain rfl := (row_same hu hu eq).2
  rcases bar_stage ht ev hr hk raw shape at_ with W|⟨_,d,w,W,Q⟩
  · exact .inl ⟨_,_,t,i,v,.inr ⟨ht,rfl,warp⟩,rfl,rfl,rfl,W⟩
  exact .inr ⟨_,t,i,d,v,w,⟨ht,rfl,warp⟩,rfl,rfl,W,Q⟩

theorem rules (F : Frame H) (C : Certified H) (R : Corr.Fix.Certified H) (hu : u<2)
    (ret : (plan H x u).Active none → ∃ z, (plan H x u).Word H.X none z) :
    (plan H x u).Rules H.X := by
  apply (ordered C R x hu).rules
  intro l
  cases l
  · exact ret
  exact (confined F C R hu).word

end Lachesis.FA4SplitContext.Soft.Link

#print axioms Lachesis.FA4SplitContext.Soft.Link.confined
