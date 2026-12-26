import Kernels.FA4Causal.Ring.Plan

/-!
# The source of an object operation

A read of an isolated word has a single source. The source is either the
initialization or a single labelled update. In the latter case every byte
reads from that update by single-copy atomicity. Atomicity identifies the entire
coherence prefix just before an update with the prefix through its source.
-/

namespace Lachesis.Exec.Ring.Plan

variable {I : Ids} [I.One] {E W : Type} {G : Exec I E} {P : Plan W E}
  {w : W} {a b q r s z : E}

structure Reading (P : Plan W E) (G : Exec I E) (z r : E) : Prop where
  dom : P.dom r
  reads : G.Reads r
  ni : ¬G.IsInit r
  object : G.obj r ∨ G.blocks r
  fp : G.SameFp r z

/-- One step of a word's history. -/
def Link (G : Exec I E) (a b : E) : Prop := G.ReadsFrom a b ∧ G.AtomicWith a b

structure Source (P : Plan W E) (G : Exec I E) (w : W) (z r s : E) : Prop where
  kind : s = z ∨ P.Arr w s
  all : ∀ l, G.In r l → G.rf s l r

theorem Rules.write (H : P.Rules G) (h : P.Arr w a) : G.Writes a :=
  (H.modifies h).choose_spec.writes

theorem Rules.reading (H : P.Rules G) (hw : P.Word G w z) (h : P.Arr w a) :
    P.Reading G z a := by
  obtain ⟨_,hm⟩ := H.modifies h
  exact ⟨H.domArr h, hm.reads, hm.ni, .inl hm.obj, hw.arr _ h⟩

theorem Rules.waiting (H : P.Rules G) (ha : G.Admitted)
    (hw : P.Word G w z) (h : P.Wait w q) : P.Reading G z q := by
  obtain ⟨_,hr⟩ := H.returns ha h
  exact ⟨H.domWait h, hr.reads, hr.ni, .inr hr.blocks, hw.wait _ h⟩

namespace Word

theorem overlap (hw : P.Word G w z) (ha : P.Arr w a) (hb : P.Arr w b) : G.Overlap a b := by
  obtain ⟨l,hl⟩ := hw.byte
  exact ⟨l, (hw.arr a ha l).mpr hl, (hw.arr b hb l).mpr hl⟩

theorem init_co (hw : P.Word G w z) (H : P.Rules G) (h : G.Admitted) (ha : P.Arr w a) :
    G.co z a := by
  obtain ⟨l,hl⟩ := hw.byte
  have hr := H.reading hw ha
  have hov : G.Overlap z a := ⟨l, hl, (hr.fp l).mpr hl⟩
  have hne : z ≠ a := fun e => hw.fresh (e.symm ▸ hr.reads)
  rcases hw.first a hr.dom hr.reads hr.object hr.fp hr.ni with hi | hc
  · exact h.wf.co_init z a hi (H.write ha) hov hne
  · exact h.co_of_cause hw.writes (H.write ha) hov hne hc

theorem source (hw : P.Word G w z) (H : P.Rules G) (h : G.Admitted)
    (hr : P.Reading G z r) : ∃ s, P.Source G w z r s := by
  classical
  have kind : ∀ s l, G.rf s l r → s = z ∨ P.Arr w s := by
    intro s l hrf
    obtain ⟨hs,-,hsl,hrl⟩ := h.wf.rf_wf s l r hrf
    have hl := (hr.fp l).mp hrl
    apply (hw.cover s (H.down (.single (.inr (.inr ⟨l, hrf⟩))) hr.dom) hs ⟨l,hsl,hl⟩).resolve_left
    rintro ⟨hi,hz⟩
    exact h.no_read_init hrf hi hw.writes hl hz (fun e => hw.fresh (e.symm ▸ hr.reads))
      ((hw.first _ hr.dom hr.reads hr.object hr.fp hr.ni).resolve_left hz)
  by_cases hall : ∀ l, G.In r l → G.rf z l r
  · exact ⟨z, .inl rfl, hall⟩
  push Not at hall
  obtain ⟨l,hl,hn⟩ := hall
  obtain ⟨s,hs⟩ := h.wf.rf_total r l hr.reads hl
  have hsa := (kind s l hs).resolve_left (fun e => hn (e ▸ hs))
  have atom : ∀ a, P.Arr w a → G.AtomicWith r a := fun a h' =>
    (hw.atomic a h' r hr.dom hr.reads hr.object hr.fp hr.ni).symm
  refine ⟨s, .inr hsa, fun l' hl' => ?_⟩
  obtain ⟨b,hb⟩ := h.wf.rf_total r l' hr.reads hl'
  have hnco := h.atomic hb (atom _ hsa) (.inr ⟨l,hs⟩)
  suffices b = s from this ▸ hb
  rcases kind b l' hb with rfl | hba
  · exact (hnco (hw.init_co H h hsa)).elim
  by_contra hne
  exact h.atomic hs (atom _ hba) (.inr ⟨l',hb⟩)
    ((h.wf.co_total b s (H.write hba) (H.write hsa) (hw.overlap hba hsa) hne).resolve_left hnco)

end Word

namespace Source

theorem byte (hs : P.Source G w z r s) (hw : P.Word G w z) (hr : P.Reading G z r) :
    ∃ l, G.In z l ∧ G.rf s l r := by
  obtain ⟨l,hl⟩ := hw.byte
  exact ⟨l, hl, hs.all l ((hr.fp l).mpr hl)⟩

theorem value (hs : P.Source G w z r s) (hw : P.Word G w z) (h : G.Admitted)
    (hr : P.Reading G z r) (ho : (G.wv s).obj) : G.rv r = G.wv s := by
  obtain ⟨l,hl⟩ := hw.byte
  classical
  exact h.rv_src hr.reads hs.all ((hr.fp l).mpr hl) ho

theorem before (hs : P.Source G w z r s) (hw : P.Word G w z)
    (hr : P.Reading G z r) (hsa : P.Arr w s) : G.Before s r ∧ Link G s r := by
  obtain ⟨l,_,hl⟩ := hs.byte hw hr
  exact ⟨.single (.inr (.inr ⟨l,hl⟩)),
    ⟨⟨l,hl⟩,hs.all⟩,hw.atomic _ hsa _ hr.dom hr.reads hr.object hr.fp hr.ni⟩

theorem of_cause (hs : P.Source G w z r s) (H : P.Rules G) (hw : P.Word G w z)
    (h : G.Admitted) (hr : P.Reading G z r) (ha : P.Arr w a) (hne : a ≠ r) (hc : G.Cause a r) :
    a = s ∨ G.co a s := by
  obtain ⟨l,hl,hrf⟩ := hs.byte hw hr
  exact or_iff_not_imp_left.mpr fun hne' =>
    h.co_of_cause_rf hrf (H.write ha) ((hw.arr a ha l).mpr hl) hne' hne hc

theorem prior (hs : P.Source G w z r s) (H : P.Rules G) (hw : P.Word G w z)
    (h : G.Admitted) (hr : P.Arr w r) (ha : P.Arr w a) :
    G.co a r ↔ a = s ∨ G.co a s := by
  have rd := H.reading hw hr
  obtain ⟨l,hl,hrf⟩ := hs.byte hw rd
  obtain ⟨hco,hat⟩ := h.rmw_source hrf (H.write hr)
  constructor
  · intro har
    apply or_iff_not_imp_left.mpr
    intro hne
    have hal := (hw.arr a ha l).mpr hl
    have hrf' := h.wf.rf_wf _ _ _ hrf
    apply (h.wf.co_total a s (H.write ha) hrf'.1 ⟨l,hal,hrf'.2.2.1⟩ hne).resolve_right
    exact fun hsa => hat a
      (hw.atomic a ha r rd.dom rd.reads rd.object rd.fp rd.ni) ⟨hsa, har⟩
  · rintro (rfl | has)
    · exact hco
    · exact h.wf.co_trans a s r has hco (hw.overlap ha hr)

/-- What a thread reads of a word is no older than what it read of it before. -/
theorem mono {s' r' : E} (hs : P.Source G w z r s) (H : P.Rules G) (hw : P.Word G w z)
    (h : G.Admitted) (hr : P.Reading G z r) (hr' : P.Reading G z r') (ho : G.obj r) (ho' : G.obj r')
    (hpo : G.po r r') (hb : G.Before r r') (hs' : P.Source G w z r' s') : s = s' ∨ G.co s s' := by
  obtain ⟨l,hl,hrf⟩ := hs.byte hw hr
  obtain ⟨l',hl',hrf'⟩ := hs'.byte hw hr'
  have w1 := h.wf.rf_wf _ _ _ hrf; have w2 := h.wf.rf_wf _ _ _ hrf'
  have in1 : ∀ l, G.In z l → G.In s l := fun l k => (h.wf.rf_wf _ _ _ (hs.all l ((hr.fp l).mpr k))).2.2.1
  have in2 : ∀ l, G.In z l → G.In s' l := fun l k => (h.wf.rf_wf _ _ _ (hs'.all l ((hr'.fp l).mpr k))).2.2.1
  refine or_iff_not_imp_left.mpr fun hne => (h.wf.co_total s s' w1.1 w2.1 ⟨l, in1 l hl, in2 l hl⟩ hne).resolve_right fun hco => ?_
  have hsa : P.Arr w s := hs.kind.resolve_left fun e => by
    subst e
    rcases hs'.kind with rfl | ha
    · exact hne rfl
    · exact h.co_cycle hco (hw.init_co H h ha)
  have hsr : s ≠ r' := by rintro rfl; exact h.time.2 _ _ _ hrf hb
  have hos : G.obj s := let ⟨_, u⟩ := H.modifies hsa; u.obj
  let S : Set E := {r, r', s}
  have rd (x : S) : G.obj x ∧ G.SameFp x z := by
    obtain ⟨x, rfl | rfl | rfl⟩ := x
    · exact ⟨ho, hr.fp⟩
    · exact ⟨ho', hr'.fp⟩
    · exact ⟨hos, (H.reading hw hsa).fp⟩
  let e₁ : S := ⟨r, by simp [S]⟩
  let e₂ : S := ⟨r', by simp [S]⟩
  let e₃ : S := ⟨s, by simp [S]⟩
  have a : G.po (e₁ : E) e₂ ∨ G.Com (e₁ : E) e₂ := .inl hpo
  have b : G.po (e₂ : E) e₃ ∨ G.Com (e₂ : E) e₃ := .inr (.inr (.inr ⟨s', l', hrf', in1 l' hl', hsr.symm, hco⟩))
  have c : G.po (e₃ : E) e₁ ∨ G.Com (e₃ : E) e₁ := .inr (.inl ⟨l, hrf⟩)
  exact h.scPerLoc S (fun a b => .inr ⟨(rd a).1, (rd b).1, fun l => ((rd a).2 l).trans ((rd b).2 l).symm⟩) e₁ (.tail (.tail (.single a) b) c)

end Source
end Lachesis.Exec.Ring.Plan
