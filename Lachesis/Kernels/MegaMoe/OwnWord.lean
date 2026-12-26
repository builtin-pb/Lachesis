import Kernels.MegaMoe.OwnRing
import Proofs.Kit.ByLocation

/-! # A barrier's word that keeps to a ring is safe -/

namespace Lachesis.Exec.Ring.Rota
open Plan (Reading)

variable {I : Ids} [I.One] {E W : Type} {G : Exec I E} {P : Rota W E} {w : W} {a e z : E}

/-- What an arrival leaves is a state of the barrier. -/
theorem Rules.left (H : P.Rules G) (h : G.Admitted) (ha : P.Arr w a) : ∃ m S, G.wv a = (P.mode w m).state m S := by
  obtain ⟨m, p, ha⟩ := ha
  obtain ⟨n, T, hh⟩ := ((H.good h a).arr ha).history
  exact ⟨n, T, hh.value⟩

/-- **The place of a barrier's word is safe**, where each use but the one that sets it up is an arrival, a wait or a query of a phase, by the block's own. -/
theorem Word.safe (hw : P.Word G w z) (H : P.Rules G) (h : G.Admitted) {l : I.Loc} {done : Prop} (hz : ∃ t r k fp c, G.ev z = .own t r k (.acc ⟨fp, .fresh c⟩)) (hl : G.In z l) (hn : (P.mode w 0).named = false)
    (uses : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → e = z ∨ G.Reads e ∧ G.obj e ∧ G.SameFp e z ∧
      (G.Writes e ∨ (∃ c, Acquire G e (.parity c)) ∨ ∃ t r k fp sem odd v, G.ev e = .own t r k (.acc ⟨fp, .read sem (.test (.parity odd)) v⟩)))
    (init : ∀ {w}, G.IsInit w → G.In w l → (G.wv w).obj = false) (sp : G.space l ≠ .local) (near : ∀ {e}, ¬G.Remote e l) : G.Protected l done := by
  have zi : ¬G.IsInit z := by obtain ⟨_, _, _, _, _, hz⟩ := hz; exact not_init_own hz
  have arr {e} (hi : ¬G.IsInit e) (hwr : G.Writes e) (he : G.In e l) : e = z ∨ P.Arr w e := by
    rcases hw.cover e hwr ⟨l, he, hl⟩ (H.earlier h e) with ⟨h1, -⟩ | h1
    · exact (hi h1).elim
    · exact h1
  have first {b} (hb : ¬G.IsInit b) (hm : G.IsMemOp b) (hbl : G.In b l) (hne : b ≠ z) : G.Cause z b := by
    obtain ⟨h1, h2, h3, -⟩ := (uses hb hm hbl).resolve_left hne
    exact (hw.first b h1 (.inl h2) h3 hb).resolve_left zi
  refine ⟨fun {a b} hne hwr hm hi hi' ha hb _ => ?_, ?_, ?_, ?_, fun _ _ _ _ _ _ => sp, fun _ _ hr => (near hr).elim, ?_⟩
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
    rcases arr hi hwr ha with rfl | h1
    · obtain ⟨_, _, _, _, _, hz⟩ := hz
      simp only [wv, hz, acc?, Option.some.injEq]; rfl
    · obtain ⟨m, S, hv⟩ := H.left h h1
      rw [hv]
      cases hmo : P.mode w m <;> rfl
end Lachesis.Exec.Ring.Rota
#print axioms Lachesis.Exec.Ring.Rota.Word.safe
