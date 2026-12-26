import Kernels.MegaMoe.Ring2.Induction

/-!
# The phase window and nonblocking tests

An update's return path ends at a wait for its phase. The wait cannot
have seen a later phase: that would include this same update. Thus the
return path proves that a successful query saw exactly the phase required
by D58. The same prefix theorem covers the relaxed test of a wait loop.
-/

namespace Lachesis.Exec.Ring2.Plan

variable {I : Ids} [I.One] {E W : Type} {G : Exec I E} {P : Plan W E}
  {w : W} {a b q s z : E} {m p : Nat}

theorem Rules.earlier (H : P.Rules G) (h : G.Admitted) (e : E) : P.Earlier G e :=
  fun _ _ q hq _ => ((H.good h q).wait hq).reached

theorem Rules.return_path (H : P.Rules G) (h : G.Admitted) (ha : P.arr w (m+1) p a) :
    ∃ q, P.wait w (m+1) q ∧ G.Before q a ∧ (G.rv q).phase = m+1 := by
  obtain ⟨q,hq,hbef⟩ := H.reuse ha (H.earlier h a)
  have hr := (H.good h q).wait hq
  refine ⟨q,hq,hbef,Nat.le_antisymm (Nat.le_of_not_lt ?_) hr.lower⟩
  intro hlt
  obtain ⟨a',ha',hbef',_⟩ := hr.seen _ hlt _ (H.bounds ha)
  have := H.unique ha' ha
  subst a'
  exact h.time.1 _ (hbef.trans hbef')

/-- Only the initialization and memory's own initial write can be writes
without reads. Neither can intervene after a query of the object. -/
theorem Word.no_reset (hw : P.Word G w z) (H : P.Rules G) (h : G.Admitted)
    (ha : P.Arr w a) (hr : Reading G z q) :
    ¬∃ s l f, G.rf s l q ∧ ¬G.Reads f ∧ G.co s f ∧ G.co f a := by
  rintro ⟨s,l,f,hrf,hf,hsf,hfa⟩
  obtain ⟨hfw,_,l',hfl,hal⟩ := h.wf.co_wf _ _ hfa
  obtain ⟨hs,_,hov⟩ := h.wf.co_wf _ _ hsf
  rcases hw.cover f hfw ⟨l',hfl,(hw.arr _ ha l').mp hal⟩ (H.earlier h _) with ⟨hi,_⟩ | rfl | hf'
  · have hne : f ≠ s := by rintro rfl; exact h.wf.co_irrefl _ hsf
    obtain ⟨k,hk,hk'⟩ := hov
    exact h.co_cycle hsf (h.wf.co_init _ _ hi hs ⟨k,hk',hk⟩ hne)
  · obtain ⟨b,hb⟩ := hw.source H h hr (H.earlier h _)
    have hq := (h.wf.rf_wf _ _ _ hrf).2.2.2
    have := h.wf.rf_unique _ _ _ _ hrf (hb.all l hq)
    subst b
    rcases hb.kind with rfl | ha'
    · exact h.wf.co_irrefl _ hsf
    exact h.co_cycle hsf (hw.init_co H h ha')
  · exact hf (H.reading hw hf').reads

/-- **An update of a word of the plan is in its phase's window.** -/
theorem Rules.in_window (H : P.Rules G) (h : G.Admitted) (ha : P.Arr w a) (hmb : G.mbUpdate a) (hpos : (G.rv a).phase ≥ 1) :
    ∃ q, (∃ x ∈ G.acc? q, x.2.query ∧ x.2.answers) ∧ G.SameFp q a ∧ (G.rv q).phase = (G.rv a).phase ∧ G.BaseOrBefore q a ∧
      ¬∃ s l f, G.rf s l q ∧ ¬G.Reads f ∧ G.co s f ∧ G.co f a := by
  have ha' := ha
  obtain ⟨m,p,ha⟩ := ha
  have hp := ((H.good h a).arr ha).phase
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨q,hq,hbef,heq⟩ := H.return_path h ha
    have hq' : P.Wait w q := ⟨_,hq⟩
    obtain ⟨z,hw⟩ := H.word w ⟨a,.inl ha'⟩
    have hr := H.waiting h hw hq'
    have hfp : G.SameFp q a := fun l => (hr.fp l).trans (hw.arr a ha' l).symm
    rcases H.test hq with ⟨_,hc⟩ | ⟨hnamed,_⟩
    · exact ⟨q,(hc.returns h).query _ rfl,hfp,heq.trans hp.symm,.inr hbef,hw.no_reset H h ha' hr⟩
    have hu := ((H.update ha).modifies (Mode.upd_obj ..)).update
    cases he : P.mode w (m+1) <;> simp [he, Mode.named] at hnamed
    simp [mbUpdate,hu,he,Mode.upd] at hmb

theorem Rules.test_defined (H : P.Rules G) (h : G.Admitted) (hw : P.Word G w z)
    (hn : (P.mode w 0).named = false) (hfp : G.SameFp q z)
    {t r k fp sem odd v} (hq : G.ev q = .own t r k (.acc ⟨fp, .read sem (.test (.parity odd)) v⟩)) :
    ∀ x ∈ G.acc? q, x.2.defined := by
  have hr : Reading G z q :=
    ⟨by simp [Reads, acc?, hq, Op.reads], not_init_own hq,
      .inl (by simp [obj, acc?, hq, Op.obj, Cond.obj]), hfp⟩
  obtain ⟨s,hs⟩ := hw.source H h hr (H.earlier h _)
  have ih : P.EarlierGood G q := fun _ _ => H.good h _
  obtain ⟨m,S,hh⟩ := ih.history H h hw hr hs
  have hrv : G.rv q = v := by simp [rv,acc?,hq,Op.rv?]
  have hv := hrv.symm.trans (hh.read h hw hr hs)
  have hn := (H.named w m).trans hn
  cases he : P.mode w m <;> simp [he, Mode.named] at hn
  all_goals simp [acc?, hq, hv, he, Mode.state, Op.defined, Cond.eval]

#print axioms Rules.test_defined

end Lachesis.Exec.Ring2.Plan
