import Kernels.FA4Backward.Ring.Induction

/-!
# Phase windows

Adapt Kernels.FA4Causal.Ring.Window. The return path gives one exact
phase for each reuse, even if a different listener can lag or advance.
The same history supplies definedness of the first, nonblocking test.
-/

namespace Lachesis.Exec.Ring.Plan.Protocol

variable {I : Ids} {E W : Type} {G : Exec I E} {P : Plan W E} {shape : W → Nat → Mode}
  {w : W} {a b q s z : E} {m p : Nat}

theorem earlier (H : P.Protocol shape G) (h : G.Admitted) (e : E) : P.Previous shape G e :=
  fun _ _ q hq _ => ((H.good h q).wait hq).reached

theorem return_path (H : P.Protocol shape G) (h : G.Admitted) (ha : P.arr w (m+1) p a) :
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
theorem no_reset (hd : ∀ e, P.dom e) (hw : P.Word G w z) (H : P.Protocol shape G) (h : G.Admitted)
    (ha : P.Arr w a) (hr : P.Reading G z q) :
    ¬∃ s l f, G.rf s l q ∧ ¬G.Reads f ∧ G.co s f ∧ G.co f a := by
  rintro ⟨s,l,f,hrf,hf,hsf,hfa⟩
  obtain ⟨hfw,_,l',hfl,hal⟩ := h.wf.co_wf _ _ hfa
  obtain ⟨hs,_,hov⟩ := h.wf.co_wf _ _ hsf
  rcases hw.cover f (hd f) hfw ⟨l',hfl,(hw.arr _ ha l').mp hal⟩ with ⟨hi,_⟩ | rfl | hf'
  · have hne : f ≠ s := by rintro rfl; exact h.wf.co_irrefl _ hsf
    obtain ⟨k,hk,hk'⟩ := hov
    exact h.co_cycle hsf (h.wf.co_init _ _ hi hs ⟨k,hk',hk⟩ hne)
  · obtain ⟨b,hb⟩ := H.source hw h hr
    have hq := (h.wf.rf_wf _ _ _ hrf).2.2.2
    have := h.wf.rf_unique _ _ _ _ hrf (hb.all l hq)
    subst b
    rcases hb.kind with rfl | ha'
    · exact h.wf.co_irrefl _ hsf
    exact h.co_cycle hsf (H.init_co hw h ha')
  · exact hf (H.reading hw hf').reads

theorem test_defined (hd : ∀ e, P.dom e) (H : P.Protocol shape G) (h : G.Admitted) (hw : P.Word G w z)
    (hn : (P.mode w).named = false) (hfp : G.SameFp q z)
    {t r k fp sem odd v} (hq : G.ev q = .own t r k (.acc ⟨fp, .read sem (.test (.parity odd)) v⟩)) :
    ∀ x ∈ G.acc? q, x.2.defined := by
  have hr : P.Reading G z q :=
    ⟨hd _, by simp [Reads, acc?, hq, Op.reads], not_init_own hq,
      .inl (by simp [obj, acc?, hq, Op.obj, Cond.obj]), hfp⟩
  obtain ⟨s,hs⟩ := H.source hw h hr
  have ih : P.EarlierCorrect shape G q := fun _ _ => H.good h _
  obtain ⟨m,S,hh⟩ := ih.history H h hw hr hs
  have hrv : G.rv q = v := by simp [rv,acc?,hq,Op.rv?]
  have hv := hrv.symm.trans (read hh h hw hr hs)
  rw [← H.named w m] at hn
  cases he : shape w m <;> simp [he, Mode.named] at hn
  all_goals simp [acc?, hq, hv, he, Mode.state, Op.defined, Cond.eval]

end Lachesis.Exec.Ring.Plan.Protocol
