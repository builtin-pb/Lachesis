import Kernels.MegaMoe.RingR
import Kernels.MegaMoe.RingS
import Proofs.Kit.ByLocation

/-! # Safety of a place that the pair's other block uses too

As `Protected.of_data` for data, and as `Word.safe` for a barrier's word, but that a use from the other block is asked to lie in the block's life. -/

namespace Lachesis.Exec

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {l : I.Loc}

/-- **Data that both blocks of a pair use.** -/
theorem Protected.of_shared {T : E → Prop} {done : Prop} (ha : G.Admitted) (classify : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → T e) (initial : ∀ {w e}, T e → G.In e l → G.IsInit w → G.In w l → (G.wv w).obj = false) (data : ∀ {e}, T e → G.Data e)
    (life : done → ∀ {e}, T e → G.In e l → G.InLifetime (G.home l) e) (num : ∀ {e}, T e → G.Writes e → ∃ n, G.wv e = .num n)
    (order : ∀ {e x}, T e → T x → G.In e l → G.In x l → G.Writes e → e ≠ x → (G.SameUnit e x → (G.operand? x).any (· != .acc)) → G.Cause e x ∨ G.Cause x e) (cover : ∀ {e}, T e → G.In e l → G.Reads e → ∃ x, T x ∧ G.Writes x ∧ G.In x l ∧ x ≠ e ∧ G.Cause x e) : G.Protected l done := by
  refine ⟨fun hne hw hm hi hi' hl hl' hu => (order (classify hi (.inr hw) hl) (classify hi' hm hl') hl hl' hw hne hu).elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inl h)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r w hr hi _ hl hw hl'
    by_cases h : G.IsInit w
    · obtain ⟨x, hx, hxw, hxl, hne, hc⟩ := cover (classify hi (.inl hr) hl) hl hr
      by_cases he : w = x
      · subst w; exact .inl (num hx hxw)
      exact .inr (.inr ⟨x, hxw, hxl, ha.wf.co_init _ _ h hxw ⟨l, hl', hxl⟩ he, hne, hc⟩)
    exact .inl (num (classify h (.inr hw) hl') hw)
  · intro hf e hi hm hl op hop
    obtain ⟨ho, _, hd⟩ := data (classify hi hm hl)
    exact hd op hop (fun hr => hf.value ha hr ho)
  · intro a b hc _ ho hw hi' hl hl'
    by_cases hi : G.IsInit a
    · exact Bool.false_ne_true ((initial (classify hi' (.inr hw.1) hl') hl' hi hl).symm.trans ho)
    have hw := (ha.wf.co_wf _ _ hc).1
    obtain ⟨_, hv⟩ := num (classify hi (.inr hw) hl) hw
    rw [hv] at ho; cases ho
  · intro _ e hi hm hl hs
    exact ((data (classify hi hm hl)).2.1 hs).elim
  · intro hd e h
    exact life hd (classify h.not_init h.1 h.2.1) h.2.1
  · intro _ _ a hw hi hl _
    obtain ⟨_, hv⟩ := num (classify hi (.inr hw) hl) hw
    rw [hv]; rfl
end Lachesis.Exec

namespace Lachesis.Exec.Ring
open Plan (Reading)

variable {I : Ids} [I.One] {E W : Type} {G : Exec I E} {P : Plan W E} {w : W} {a e z : E}

/-- **The place of a barrier's word is safe**, where each use but the one that sets it up is an arrival, a wait or a query of a phase, and one from the other block falls into the block's life. -/
theorem Plan.Word.guarded (hw : P.Word G w z) (H : P.Rules G) (h : G.Admitted) {l : I.Loc} {done : Prop} (hz : ∃ t r k fp c, G.ev z = .own t r k (.acc ⟨fp, .fresh c⟩)) (hl : G.In z l) (hn : (P.mode w).named = false)
    (uses : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → e = z ∨ G.Reads e ∧ G.obj e ∧ G.SameFp e z ∧
      (G.Writes e ∨ (∃ c, Acquire G e (.parity c)) ∨ ∃ t r k fp sem odd v, G.ev e = .own t r k (.acc ⟨fp, .read sem (.test (.parity odd)) v⟩)))
    (init : ∀ {w}, G.IsInit w → G.In w l → (G.wv w).obj = false) (sp : G.space l ≠ .local) (life : done → ∀ {e}, G.Remote e l → G.InLifetime (G.home l) e) : G.Protected l done := by
  have zi : ¬G.IsInit z := by obtain ⟨_, _, _, _, _, hz⟩ := hz; exact not_init_own hz
  have arr {e} (hi : ¬G.IsInit e) (hwr : G.Writes e) (he : G.In e l) : e = z ∨ P.Arr w e := by
    rcases hw.cover e hwr ⟨l, he, hl⟩ (H.earlier h e) with ⟨h1, -⟩ | h1
    · exact (hi h1).elim
    · exact h1
  have first {b} (hb : ¬G.IsInit b) (hm : G.IsMemOp b) (hbl : G.In b l) (hne : b ≠ z) : G.Cause z b := by
    obtain ⟨h1, h2, h3, -⟩ := (uses hb hm hbl).resolve_left hne
    exact (hw.first b h1 (.inl h2) h3 hb).resolve_left zi
  refine ⟨fun {a b} hne hwr hm hi hi' ha hb _ => ?_, ?_, ?_, ?_, fun _ _ _ _ _ _ => sp, life, ?_⟩
  · by_cases ea : a = z
    · subst ea; exact .inr (.inl (first hi' hm hb (Ne.symm hne)))
    by_cases eb : b = z
    · subst eb; exact .inr (.inr (.inl (first hi (.inr hwr) ha hne)))
    obtain ⟨-, h2, h3, -⟩ := (uses hi (.inr hwr) ha).resolve_left ea
    obtain ⟨-, g2, g3, -⟩ := (uses hi' hm hb).resolve_left eb
    exact .inl (.inr ⟨h2, g2, fun l => (h3 l).trans (g3 l).symm⟩)
  · intro r _ hr hi ho hrl _ _
    rcases uses hi (.inl hr) hrl with rfl | ⟨-, h2, -⟩
    · exact (hw.fresh hr).elim
    · rw [h2] at ho; cases ho
  · intro _ e hi hm he op hop
    rcases uses hi hm he with rfl | ⟨h1, h2, h3, h4 | ⟨c, h4⟩ | ⟨_, _, _, _, _, _, _, h4⟩⟩
    · obtain ⟨_, _, _, _, _, hz⟩ := hz
      simp only [acc?, hz, Option.mem_def, Option.some.injEq] at hop
      subst hop; rfl
    · rcases arr hi h4 he with rfl | ⟨m, p, ha⟩
      · exact (hw.fresh h1).elim
      · exact ((H.good h e).arr ha).defined op hop
    · exact (h4.returns h).defined op hop
    · exact H.test_defined h hw hn h3 h4 op hop
  · intro a b hco _ ho hb hi ha hbl
    rcases uses hi (.inr hb.1) hbl with rfl | ⟨h1, -⟩
    · by_cases hai : G.IsInit a
      · rw [init hai ha] at ho; cases ho
      rcases arr hai (h.wf.co_wf _ _ hco).1 ha with rfl | h1
      · exact h.wf.co_irrefl _ hco
      · exact h.co_cycle hco (hw.init_co H h h1)
    · exact hb.2 h1
  · intro _ _ a hwr hi ha _
    rcases arr hi hwr ha with rfl | ⟨m, p, h1⟩
    · obtain ⟨_, _, _, _, _, hz⟩ := hz
      simp only [wv, hz, acc?, Option.some.injEq]; rfl
    · obtain ⟨n, T, hh⟩ := ((H.good h a).arr h1).history
      rw [hh.value]
      cases P.mode w <;> rfl
end Lachesis.Exec.Ring
#print axioms Lachesis.Exec.Ring.Plan.Word.guarded
