import Kernels.GemmFp4.Ring.Plan

/-!
# The source of an object operation

A read of an isolated word has a single source. The source is either the
initialization or a single labelled update. In the latter case every byte
reads from that update by single-copy atomicity. Atomicity identifies the entire
coherence prefix just before an update with the prefix through its source.
-/

namespace Lachesis.GemmFp4.Ring.Plan

open Exec

variable {I : Ids} [I.One] {E W : Type} {G : Exec I E} {P : Plan W E}
  {w : W} {a b q r s z : E}

structure Reading (G : Exec I E) (z r : E) : Prop where
  reads : G.Reads r
  ni : ¬G.IsInit r
  object : G.obj r
  fp : G.SameFp r z

/-- One step of a word's history. -/
def Link (G : Exec I E) (a b : E) : Prop := G.ReadsFrom a b ∧ G.AtomicWith a b

structure Source (P : Plan W E) (G : Exec I E) (w : W) (z r s : E) : Prop where
  kind : s = z ∨ P.Arr w s
  all : ∀ l, G.In r l → G.rf s l r

omit [I.One] in
theorem Rules.write (H : P.Rules G) (h : P.Arr w a) : G.Writes a :=
  (H.modifies h).choose_spec.writes

omit [I.One] in
theorem Rules.reading (H : P.Rules G) (hw : P.Word G w z) (h : P.Arr w a) :
    Reading G z a := by
  obtain ⟨_,hm⟩ := H.modifies h
  exact ⟨hm.reads, hm.ni, hm.obj, hw.arr _ h⟩

omit [I.One] in
theorem Rules.waiting (H : P.Rules G) (ha : G.Admitted)
    (hw : P.Word G w z) (h : P.Wait w q) : Reading G z q := by
  obtain ⟨_,hr⟩ := H.returns ha h
  refine ⟨hr.reads, hr.ni, ?_, hw.wait _ h⟩
  obtain ⟨_,act⟩ := h
  rcases H.test act with ⟨_,t⟩|⟨_,_,_,_,_,_,_,t⟩ <;> exact t.obj rfl

omit [I.One] in
theorem Reading.atomic (x : Reading G z a) (y : Reading G z b) : G.AtomicWith a b :=
  .inr ⟨x.object,y.object,fun l => (x.fp l).trans (y.fp l).symm⟩

namespace Word

omit [I.One] in
theorem overlap (hw : P.Word G w z) (ha : P.Arr w a) (hb : P.Arr w b) : G.Overlap a b := by
  obtain ⟨l,hl⟩ := hw.byte
  exact ⟨l, (hw.arr a ha l).mpr hl, (hw.arr b hb l).mpr hl⟩

omit [I.One] in
theorem init_co (hw : P.Word G w z) (H : P.Rules G) (h : G.Admitted) (ha : P.Arr w a) :
    G.co z a := by
  obtain ⟨l,hl⟩ := hw.byte
  have hr := H.reading hw ha
  have hov : G.Overlap z a := ⟨l, hl, (hr.fp l).mpr hl⟩
  have hne : z ≠ a := fun e => hw.fresh (e.symm ▸ hr.reads)
  rcases hw.first a hr.object hr.fp hr.ni with hi | hc
  · exact h.wf.co_init z a hi (H.write ha) hov hne
  · exact h.co_of_cause hw.writes (H.write ha) hov hne hc

omit [I.One] in
theorem source (hw : P.Word G w z) (H : P.Rules G) (h : G.Admitted)
    (hr : Reading G z r) : ∃ s, P.Source G w z r s := by
  classical
  have kind : ∀ s l, G.rf s l r → s = z ∨ P.Arr w s := by
    intro s l hrf
    obtain ⟨hs,-,hsl,hrl⟩ := h.wf.rf_wf s l r hrf
    have hl := (hr.fp l).mp hrl
    apply (hw.cover s hs ⟨l,hsl,hl⟩).resolve_left
    rintro ⟨hi,hz⟩
    exact h.no_read_init hrf hi hw.writes hl hz (fun e => hw.fresh (e.symm ▸ hr.reads))
      ((hw.first _ hr.object hr.fp hr.ni).resolve_left hz)
  by_cases hall : ∀ l, G.In r l → G.rf z l r
  · exact ⟨z, .inl rfl, hall⟩
  push Not at hall
  obtain ⟨l,hl,hn⟩ := hall
  obtain ⟨s,hs⟩ := h.wf.rf_total r l hr.reads hl
  have hsa := (kind s l hs).resolve_left (fun e => hn (e ▸ hs))
  have atom : ∀ a, P.Arr w a → G.AtomicWith r a := fun a h' =>
    hr.atomic (H.reading hw h')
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

omit [I.One] in
theorem byte (hs : P.Source G w z r s) (hw : P.Word G w z) (hr : Reading G z r) :
    ∃ l, G.In z l ∧ G.rf s l r := by
  obtain ⟨l,hl⟩ := hw.byte
  exact ⟨l, hl, hs.all l ((hr.fp l).mpr hl)⟩

omit [I.One] in
theorem value (hs : P.Source G w z r s) (hw : P.Word G w z) (h : G.Admitted)
    (hr : Reading G z r) (ho : (G.wv s).obj) : G.rv r = G.wv s := by
  obtain ⟨l,hl⟩ := hw.byte
  classical
  exact h.rv_src hr.reads hs.all ((hr.fp l).mpr hl) ho

omit [I.One] in
theorem before (hs : P.Source G w z r s) (H : P.Rules G) (hw : P.Word G w z)
    (hr : Reading G z r) (hsa : P.Arr w s) : G.Before s r ∧ Link G s r := by
  obtain ⟨l,_,hl⟩ := hs.byte hw hr
  exact ⟨.single (.inr (.inr ⟨l,hl⟩)),
    ⟨⟨l,hl⟩,hs.all⟩,(H.reading hw hsa).atomic hr⟩

omit [I.One] in
theorem of_cause (hs : P.Source G w z r s) (H : P.Rules G) (hw : P.Word G w z)
    (h : G.Admitted) (hr : Reading G z r) (ha : P.Arr w a) (hne : a ≠ r) (hc : G.Cause a r) :
    a = s ∨ G.co a s := by
  obtain ⟨l,hl,hrf⟩ := hs.byte hw hr
  exact or_iff_not_imp_left.mpr fun hne' =>
    h.co_of_cause_rf hrf (H.write ha) ((hw.arr a ha l).mpr hl) hne' hne hc

omit [I.One] in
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
      ((H.reading hw ha).atomic rd) ⟨hsa, har⟩
  · rintro (rfl | has)
    · exact hco
    · exact h.wf.co_trans a s r has hco (hw.overlap ha hr)

end Source
end Lachesis.GemmFp4.Ring.Plan
