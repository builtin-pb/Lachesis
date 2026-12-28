import Kernels.MoeDispatch.Exchange.Receipt

/-! # The count store shares its thread with the flag store

A flag entails a preceding count and release. If the count is already
known, it is this very count by uniqueness of the last block. -/

namespace Lachesis.Dispatch.Exchange
open Front Exec Finish

variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {F : Flags H} {j s r v : Nat} {e w : H.E}

private theorem receipt_word {t : S.Thread} {P : H.Prefix t (Router.PairSupplied (S:=S) t.1)} {n z u : Nat}
    (p : Send.Plan P j s n z u) (hu : u < 8) (yes : p.last.bid.chosen) :
    (P.recd (countAt p.triggerAt n u+23)).own[0]? =
      some [.acc ⟨heapBytes t.1.val u (At.received (bank (p.last.count.phase.get 0)) s) 4,
        .write .weak (p.last.count.value.get 0%2^32)⟩] := by
  rw [Send.Plan.triggerAt,received_at p.post.path hu yes]
  rfl

theorem Copy.once (h : Copy D j s r w) (h' : Copy D j s r e)
    (E : D.Election) (hs : s < 8) (hr : r < 8) : w = e := by
  obtain ⟨t,hk,idx,lane,yes,aw⟩ := h
  obtain ⟨u,hu,id',lane',yes',ae⟩ := h'
  have hj : j < C.count := by
    have := H.contract.bound t.1
    unfold launch at idx
    omega
  rw [← lane] at aw
  rw [← lane'] at ae
  obtain ⟨_,ev⟩ := aw
  obtain ⟨_,ev'⟩ := ae
  have wt := (D.won (hk:=hk) hs idx (by omega) ev
    ((count_after _ _ _).trans (by omega))).mp yes
  have wu := (D.won (hk:=hu) hs id' (by omega) ev'
    ((count_after _ _ _).trans (by omega))).mp yes'
  obtain rfl := AllReduce.thread_ext (t:=t) (u:=u) (idx.trans id'.symm)
    (E.unique hj hs wt wu) (lane.trans lane'.symm)
  subst r
  obtain rfl : t.1.val/48 = j := by unfold launch at idx; omega
  obtain rfl : t.1.val%8 = s := by unfold launch at idx; omega
  exact AtStep.once ⟨_,ev⟩ ⟨_,ev'⟩ (D.aligned t hk) (receipt_word (D.plan t hk) hr yes)

theorem Copy.store (h : Copy D j s r w) (K : Clock H) (hs : s < 8) (hr : r < 8) :
    ∃ t : S.Thread, ∃ i x, t.1.val = launch j 1 s ∧
      H.X.ev w = .own t (t,i) 0 (.acc ⟨heapBytes t.1.val r (At.received (C.before+j) s) 4,
        .write .weak x⟩) ∧ ∀ y, CountValue D j s r y → x = y := by
  obtain ⟨t,hk,idx,rfl,yes,aw⟩ := h
  obtain rfl : t.1.val/48 = j := by unfold launch at idx; omega
  obtain rfl : t.1.val%8 = s := by unfold launch at idx; omega
  let p := D.plan t hk
  let n := C.rows (t.1.val/48) (t.1.val%8)
  let base := countAt p.triggerAt n t.2.2.val
  have pa := D.aligned t hk
  have ev := aw.action pa (receipt_word p hr yes)
  have bank := p.count_bank K pa hs idx hr yes ev (by unfold p; omega)
  rw [bank,show At.received ((C.before+t.1.val/48)%2) (t.1.val%8) =
    At.received (C.before+t.1.val/48) (t.1.val%8) by simp [At.received]] at ev
  refine ⟨t,_,_,idx,ev,?_⟩
  intro y hy
  obtain ⟨_,read,_⟩ := previous pa ev (i:=base+19) (k:=0)
    (x:=.acc ⟨heapBytes t.1.val (t.1.val%8) (At.sent t.2.2.val) 4,
      .read .weak .ret (p.last.count.value.told.own 0)⟩) (by unfold base n p; omega)
    (by unfold base; rw [Send.Plan.triggerAt,sent_at p.post.path hr yes]; rfl)
  exact hy (hk:=hk) idx rfl yes read

private theorem copy_of_sent (hw : D.Sent j s r w) :
    ∃ e f, Copy D j s r e ∧ Released H f w ∧ H.X.BaseCause e f := by
  obtain ⟨hs,hr,t,hk,idx,rfl,yes,_,ev⟩ := hw
  obtain rfl : t.1.val/48 = j := by unfold launch at idx; omega
  obtain rfl : t.1.val%8 = s := by unfold launch at idx; omega
  let p := D.plan t hk
  let n := C.rows (t.1.val/48) (t.1.val%8)
  have pa := D.aligned t hk
  obtain ⟨f,hf,po⟩ := previous pa ev (i:=postAt p.triggerAt n t.2.2.val+5) (k:=0)
    (x:=.fence (.thread .release .sys)) (by unfold p n; omega)
    (by rw [Send.Plan.triggerAt,release_at p.post.path (by omega) yes]; rfl)
  have lt : countAt p.triggerAt n t.2.2.val+23 < postAt p.triggerAt n t.2.2.val+5 := by
    rw [postAt,flagAt,ite_eq_left hr]; omega
  obtain ⟨e,he,pf⟩ := previous pa hf lt (receipt_word p hr yes)
  exact ⟨e,f,⟨t,hk,idx,rfl,yes,_,he⟩,⟨t,_,_,hf,po⟩,
    (CausalPo.ordinary pf (by simp [tcgen05,he]) (by simp [tcgen05,hf])).base.reach⟩

namespace Receipts
variable (R : Receipts D F)
include R

theorem published (hr : r < 8) (hs : s < 8) (hw : Copy D j s r w) :
    Published F j s r w := by
  intro a ha
  rw [R.dispatch] at ha
  obtain ⟨e,f,h,rel,path⟩ := copy_of_sent ha
  rw [hw.once h R.election hs hr]
  exact ⟨f,rel,path⟩

theorem forwarded (hj : j < C.count) (hr : r < 8) (hs : s < 8)
    (finished : ∀ t : S.Thread, t.1.val = launch j 1 r → ∃ q k e, H.X.ev e = .own t q k .exit) :
    ∃ w, Copy D j s r w := by
  obtain ⟨e,he⟩ := F.finished (i:=2*j) (by omega) hs hr (by rw [Exchange.dispatch]; exact finished)
  obtain ⟨w,hw,_⟩ := F.answer hs hr he
  rw [R.dispatch] at hw
  obtain ⟨a,_,h,_⟩ := copy_of_sent hw
  exact ⟨a,h⟩

end Receipts
end Lachesis.Dispatch.Exchange
#print axioms Lachesis.Dispatch.Exchange.Receipts.published
#print axioms Lachesis.Dispatch.Exchange.Receipts.forwarded
