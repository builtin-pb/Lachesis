import Proofs.Kit.Commit
import Proofs.Kit.Phase

/-!
# Composition at Tensor Memory completion points

A completion can report an access to the next thread. The path can run through ordinary synchronizations before crossing the final after-fence to another issue. A lane transfer exits via its own completion wait and an actual before-fence, with the synchronous wait edge confined to `tc_wait_order`.
-/

namespace Lachesis.Exec

variable {I : Ids} {E : Type} {G : Exec I E} {x y i j s u v f : E}

theorem Obs.reads (h : G.Admitted) (ho : G.Obs x y) : G.Reads y := by
  rcases ho with ho | ⟨ho,-⟩ <;> cases ho with
  | single step | tail _ step =>
    obtain ⟨⟨_,hr⟩,-⟩ := step
    exact (h.wf.rf_wf _ _ _ hr).2.1

theorem IsMemOp.unrestricted (h : G.IsMemOp x) : ¬G.IsRestrictedFence x := by
  cases he : G.ev x with
  | own t r k a =>
    cases a <;> simp [IsMemOp,Reads,Writes,acc?,IsRestrictedFence,he] at h ⊢
  | _ => simp [IsRestrictedFence,he]

theorem Obs.path (h : G.Admitted) (ho : G.Obs x y) (hs : G.Sync x y) : G.BasePath x y := by
  classical
  exact hs.base (IsMemOp.unrestricted (.inr (Obs.writes h ho))) (IsMemOp.unrestricted (.inl (Obs.reads h ho)))

/-- The F14 audit point. Only use the synchronous pair of the wait and the before-fence (S:41120–41121). -/
theorem tc_wait_order {a b : E} {t : I.Th} {q : I.Rec} {k : Nat} {d : AsyncWait}
    (ha : G.ev a = .own t q k (.asyncWait d)) (hd : d = .tcLd ∨ d = .tcSt)
    {q' : I.Rec} {k' : Nat} (hb : G.ev b = .own t q' k' (.fence .tcBefore))
    (hp : G.po a b) : G.CausalPo a b := by
  rcases hd with rfl | rfl <;> exact ⟨hp, .inl (by simp [tcgen05, ha, hb])⟩

/-- Only ordinary events and explicit before-fences can continue the path here.
In particular, a Tensor Memory wait must first go through tc_wait_order. -/
def OrdinaryOrBefore (G : Exec I E) (x : E) : Prop :=
  G.tcgen05 x = false ∨ ∃ t r k, G.ev x = .own t r k (.fence .tcBefore)

theorem path_plain (hp : G.po x y) (hx : G.OrdinaryOrBefore x) (hy : G.tcgen05 y = false) :
    G.BasePath x y :=
  CausalPo.base ⟨hp, by
    rcases hx with hx | ⟨_, _, _, he⟩
    exacts [.inl (hx.trans hy.symm), .inr (.inl (by simp [tcBeforeFence, he]))]⟩

/-- From what reaches the after-fence, across it, to a later `tcgen05` instruction of its thread (S:41264–41265; a
synchronous one such as a commit, S:41120–41121). The target is never ordinary, so the lemma takes no order from a
`tcgen05` event to a later ordinary one (F14). -/
theorem path_after {t : I.Th} {r : I.Rec} {k : Nat}
    (hf : G.ev f = .own t r k (.fence .tcAfter)) (hxf : G.po x f) (hfi : G.po f i)
    (hi : G.tcgen05 i = true) : G.BasePath x i :=
  (CausalPo.base ⟨hxf,.inr (.inr (by simp [tcAfterFence,hf]))⟩).trans
    (CausalPo.base ⟨hfi,.inl (by rw [hi]; simp [tcgen05,hf])⟩)

theorem Issued.reported {a : AsyncOp} (hx : G.Issued x i a) (hb : G.obj x = false)
    (ha : a.committed = true) (hp : G.po i j)
    (hj : G.asyncOp j = some .commit) (hi : G.issueOf s = some j) :
    G.CompletedBy x s := by
  obtain ⟨b,he⟩ := unitOf_some hi
  exact ⟨hb,.inr ⟨i,a,hx,by simp [TrackedByArm,he,hp,hj,ha]⟩⟩

/-- A path from an access's completion to a thread event. -/
def ReportedTo (G : Exec I E) (x y : E) : Prop := ∃ s, G.CompletedBy x s ∧ G.BasePath s y

theorem ReportedTo.trans (hx : G.ReportedTo x u) (hp : G.BasePath u v) : G.ReportedTo x v := by
  obtain ⟨s,hs,h⟩ := hx
  exact ⟨_,hs,h.trans hp⟩

theorem ReportedTo.base (hx : G.ReportedTo x i) (hy : G.obj y = false) (hi : G.issueOf y = some i) :
    G.BaseCause x y := by
  obtain ⟨s,hs,h⟩ := hx
  exact ⟨s,i,.single (.inl hs),.single (.inl ⟨hy,hi⟩),.single h⟩

/-- A report reaches a later synchronous `tcgen05` instruction of its thread at the path's end (`EndEdge`). -/
theorem ReportedTo.sync (hx : G.ReportedTo x i) (hp : G.po i y) (hy : G.syncTc y) : G.BaseCause x y := by
  obtain ⟨s,hs,h⟩ := hx
  exact ⟨s,i,.single (.inl hs),.single (.inr ⟨hp,hy⟩),.single h⟩

/-- A report reaches a later access of its thread: by program order where the access is ordinary (`path_plain`), at
the path's end where it is an allocator step (`ReportedTo.sync`). -/
theorem ReportedTo.po_acc (hx : G.ReportedTo x i) (hp : G.po i y) (hi : G.OrdinaryOrBefore i) {t r k a}
    (hy : G.ev y = .own t r k (.acc a)) : G.BaseCause x y := by
  cases ht : G.tcgen05 y
  · obtain ⟨s,hs,h⟩ := hx.trans (path_plain hp hi ht)
    exact ⟨s,y,.single (.inl hs),.refl,.single h⟩
  · exact hx.sync hp ((syncTc_acc hy).trans ht)

theorem Issued.wait_before {w : Bool} {t : I.Th} {r r' : I.Rec} {k k' : Nat}
    (hx : G.Issued x i (if w then .tcSt else .tcLd)) (hb : G.obj x = false)
    (hs : G.ev s = .own t r k (.asyncWait (if w then .tcSt else .tcLd)))
    (hf : G.ev f = .own t r' k' (.fence .tcBefore)) (his : G.po i s) (hsf : G.po s f) :
    G.ReportedTo x f := by
  refine ⟨s,⟨hb,.inr ⟨_,_,hx,?_⟩⟩, (tc_wait_order hs (by cases w <;> simp) hf hsf).base⟩
  cases w <;> simp [TrackedByArm,hs,his]

theorem Pipe.toBase (h : G.Pipe x y) : G.BaseCause x y :=
  ⟨x,y,.refl,.refl,.single (.single (.inr (.inr (.inl h))))⟩

/-- Base causality between two accesses of one Tensor Memory cell, neither a map read, is causality: both are generic
(`proxy_tmem`). -/
theorem BaseCause.on_cell {l : I.Loc} (h : G.BaseCause x y) (hx : G.In x l) (hy : G.In y l)
    (hl : G.space l = .tmem) (hne : x ≠ y) (hmx : ∀ a ok, G.operand? x ≠ some (.map a ok))
    (hmy : ∀ a ok, G.operand? y ≠ some (.map a ok)) : G.Cause x y := by
  have px := proxy_tmem hx hl hmx
  exact .inl ⟨hne,.inl ⟨h,px.trans (proxy_tmem hy hl hmy).symm,.inl px⟩⟩

end Lachesis.Exec
