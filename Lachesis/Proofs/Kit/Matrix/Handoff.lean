import Proofs.Kit.Commit
import Proofs.Kit.Phase

/-!
# Composition at Tensor Memory completion points

A completion can report an access to the next thread. The path can run through ordinary synchronizations before crossing the final after-fence to another issue. A lane transfer reaches its own completion wait, then the before-fence by Tensor Memory program order.
-/

namespace Lachesis.Exec

variable {I : Ids} {E : Type} {G : Exec I E} {x y i j s u v f : E}

theorem Obs.reads (h : G.Admitted) (ho : G.Obs x y) : G.Reads y := by
  rcases ho with ho | ⟨ho,-⟩ <;> cases ho with
  | single step | tail _ step =>
    obtain ⟨⟨⟨_,hr⟩,-⟩,-⟩ := step
    exact (h.wf.rf_wf _ _ _ hr).2.1

theorem IsMemOp.unrestricted (h : G.IsMemOp x) : ¬G.IsRestrictedFence x := by
  cases he : G.ev x with
  | own t r k a =>
    cases a <;> simp [IsMemOp,Reads,Writes,acc?,IsRestrictedFence,he] at h ⊢
  | _ => simp [IsRestrictedFence,he]

theorem Obs.path (h : G.Admitted) (ho : G.Obs x y) (hs : G.Sync x y) : G.BasePath x y := by
  classical
  exact hs.base (IsMemOp.unrestricted (.inr (Obs.writes h ho))) (IsMemOp.unrestricted (.inl (Obs.reads h ho)))

/-- A transfer's wait and a later before-fence, both `tcgen05` instructions, keep program order (S:41120–41121). -/
theorem tc_wait_order {a b : E} {t : I.Th} {q : I.Rec} {k : Nat} {d : Bool} (ha : G.ev a = .own t q k (.asyncWait (.tc d)))
    {q' : I.Rec} {k' : Nat} (hb : G.ev b = .own t q' k' (.fence .tcBefore)) (hp : G.po a b) : G.CausalPo a b :=
  .of hp (.inl (by simp [tcgen05, ha, hb]))

/-- Ordinary events and explicit before-fences can continue the path through ordinary operations. -/
def OrdinaryOrBefore (G : Exec I E) (x : E) : Prop :=
  G.tcgen05 x = false ∨ ∃ t r k, G.ev x = .own t r k (.fence .tcBefore)

theorem OrdinaryOrBefore.not_allocator (h : G.OrdinaryOrBefore x) : G.allocator x = false := by
  rcases h with h | ⟨_, _, _, h⟩
  exacts [Exec.not_allocator h, by simp [allocator, acc?, h]]

theorem path_plain (hp : G.po x y) (hx : G.OrdinaryOrBefore x) (hy : G.tcgen05 y = false) :
    G.BasePath x y := by
  rcases hx with hx | ⟨_, _, _, he⟩
  exacts [(CausalPo.ordinary hp hx hy).base, CausalPo.base (.of hp (.inr (.inl (by simp [tcBeforeFence, he]))))]

/-- From what reaches the after-fence, across it, to a later `tcgen05` instruction of its thread (S:41264–41265; a
synchronous one such as a commit, S:41120–41121). The target is never ordinary, so the lemma takes no order from a
`tcgen05` event to a later ordinary one (F14). -/
theorem path_after {t : I.Th} {r : I.Rec} {k : Nat}
    (hf : G.ev f = .own t r k (.fence .tcAfter)) (hxf : G.po x f) (hfi : G.po f i)
    (hi : G.tcgen05 i = true) (hx : G.allocator x = false) : G.BasePath x i :=
  (CausalPo.base ⟨hxf, hx, .inr (.inr (.inl (by simp [tcAfterFence,hf])))⟩).trans
    (CausalPo.base (.of hfi (.inl (by rw [hi]; simp [tcgen05,hf]))))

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
  exact hs.reach.path (h.trans (IssueEdge.base ⟨hy,hi⟩))

/-- A report reaches a later access of its thread, ordinary or an allocator's step. -/
theorem ReportedTo.po_acc (hx : G.ReportedTo x i) (hp : G.po i y) (hi : G.OrdinaryOrBefore i) {t r k a}
    (hy : G.ev y = .own t r k (.acc a)) : G.BaseCause x y := by
  obtain ⟨s,hs,h⟩ := hx
  have na : G.allocator i = false := by
    rcases hi with hi | ⟨_,_,_,he⟩
    exacts [not_allocator hi, by simp [allocator,acc?,he]]
  cases ht : G.tcgen05 y
  · exact hs.reach.path (h.trans (path_plain hp hi ht))
  · exact hs.reach.path (h.trans (CausalPo.base ⟨hp,na,.inr (.inr (.inr ((allocator_acc hy).trans ht)))⟩))

theorem Issued.wait_before {w : Bool} {t : I.Th} {r r' : I.Rec} {k k' : Nat}
    (hx : G.Issued x i (if w then .tcSt else .tcLd)) (hb : G.obj x = false)
    (hs : G.ev s = .own t r k (.asyncWait (.tc w)))
    (hf : G.ev f = .own t r' k' (.fence .tcBefore)) (his : G.po i s) (hsf : G.po s f) :
    G.ReportedTo x f := by
  have order : G.CausalPo s f := tc_wait_order hs hf hsf
  exact ⟨s, ⟨hb, .inr ⟨_, _, hx, by simp [TrackedByArm, hs, his]⟩⟩, order.base⟩

theorem Pipe.toBase (h : G.Pipe x y) : G.BaseCause x y := h.base.reach

/-- Base causality between two accesses of one Tensor Memory cell, neither a map read nor an `ld.global.nc`, is causality: both are generic
(`proxy_tmem`). -/
theorem BaseCause.on_cell {l : I.Loc} [I.Lone l] (h : G.BaseCause x y) (hx : G.In x l) (hy : G.In y l)
    (hl : G.space l = .tmem) (hne : x ≠ y) (hmx : ∀ a, G.operand? x ≠ some (.map a))
    (hmy : ∀ a, G.operand? y ≠ some (.map a)) (hnx : G.proxy x ≠ .texture) (hny : G.proxy y ≠ .texture)
    (ad : G.address x = G.address y := by simp) : G.Cause x y :=
  h.cause hne (proxy_tmem hx hl hmx hnx) (proxy_tmem hy hl hmy hny) ad

end Lachesis.Exec
