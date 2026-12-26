import Kernels.MegaMoe.StageM1
import Kernels.MegaMoe.StageM3

/-! # The words of the rings of the matrix work are safe -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- **A word of a ring is safe**, given who writes it and who reads it, and that its updates from the pair's other block fall into its block's life. -/
theorem ring_word_safe {P : Plan SW W.E} (H : P.Rules W.H) {w : SW} {off o : Nat} (ho : off ≤ o ∧ o < off + 8) (h8 : off % 8 = 0) (hn : (P.mode w 0).named = false)
    (hit : ∀ {a : W.E}, W.H.In a (sm w.c o) → ¬W.H.IsInit a → W.H.Writes a → Sets W w.c off a ∨ ∃ m p, P.arr w m p a)
    (ask : ∀ {e : W.E}, W.H.In e (sm w.c o) → ¬W.H.IsInit e → W.H.IsMemOp e → ¬W.H.Writes e → (∃ t : Thread k, t.1.val = w.c ∧ W.AsksAt t off e) ∧ P.Active w)
    (arrives : ∀ {a : W.E}, P.Arr w a → W.H.obj a = true ∧ W.H.fp a = mb w.c off) (waits : ∀ {q : W.E}, P.Wait w q → W.H.fp q = mb w.c off)
    (life : (k.prog d).Complete W.runs → ∀ {m p : Nat} {a : W.E}, P.arr w m p a → W.H.Remote a (sm w.c o) → W.H.InLifetime w.c a) : Safe W (sm w.c o) := by
  obtain ⟨hs1, hs2, -⟩ := home_sm W w.c o
  have use : ∀ {e : W.E}, ¬W.H.IsInit e → W.H.IsMemOp e → W.H.In e (sm w.c o) → Sets W w.c off e ∨ (∃ m p, P.arr w m p e) ∨ ¬W.H.Writes e ∧ (∃ t : Thread k, t.1.val = w.c ∧ W.AsksAt t off e) ∧ P.Active w := fun {e} hi hm hl => by
    by_cases hw : W.H.Writes e
    · exact (hit hl hi hw).imp id .inl
    · exact .inr (.inr ⟨hw, ask hl hi hm hw⟩)
  have init : ∀ {v}, W.H.IsInit v → W.H.In v (sm w.c o) → (W.H.wv v).obj = false := fun {v} hv hvl => by
    obtain ⟨l, x, hv⟩ := hv
    simp only [Exec.In, Exec.fp, hv, List.mem_singleton] at hvl
    subst hvl
    rw [sm_def] at hv
    simp only [Exec.wv, hv, W.he.initial_value hv]; rfl
  -- one event sets it up
  have one : ∀ {e e'}, Sets W w.c off e → Sets W w.c off e' → e = e' := fun {e e'} h h' => by
    obtain ⟨p, n0, n1, u, iz, n, g1, g2, g3, g4, g5, g6⟩ := h
    obtain ⟨p', n0', n1', u', iz', n', g1', g2', g3', g4', g5', g6'⟩ := h'
    have key : ∀ x ∈ inits, ∀ x' ∈ inits, x.2.1 = x'.2.1 → x.1 = x'.1 := by decide +kernel
    obtain rfl : p = p' := key _ g1 _ g1' rfl
    obtain ⟨rfl, rfl⟩ := init_once g1 (Fin.ext (g2.trans g2'.symm)) g4 g5 g3 g4' g5' g3'
    obtain ⟨-, n2, -, h6⟩ := init_at g1 g4 g5 g3
    exact own_one (List.getElem?_eq_getElem g4) (by rw [h6]; rfl) g6 g6'
  have mine : ∀ {e}, Sets W w.c off e → ¬W.H.Remote e (sm w.c o) := fun {e} h hr => by
    obtain ⟨_, _, _, u, _, _, _, g2, _, _, _, g6⟩ := h
    refine hr.2.2.2 ?_
    rw [hs1]; unfold Exec.originCta; rw [g6]; exact (cta_own g6).trans g2
  by_cases act : P.Active w
  · obtain ⟨z, hz⟩ := H.word w act
    -- the word's start is that event
    have in_z : ∀ l, W.H.In z l ↔ l ∈ mb w.c off := by
      obtain ⟨e, h | h⟩ := act
      · intro l; rw [← (hz.arr e h l), Exec.In, (arrives h).2]
      · intro l; rw [← (hz.wait e h l), Exec.In, waits h]
    have hl := (in_z _).2 (mem_mb.2 ⟨rfl, ho.1, ho.2⟩)
    have hi : ¬W.H.IsInit z := by
      rintro ⟨l, x, h⟩
      have h1 := (in_z _).2 (mem_mb.2 ⟨rfl, le_rfl, Nat.lt_add_of_pos_right (by decide)⟩)
      have h2 := (in_z _).2 (mem_mb.2 ⟨rfl, Nat.le_succ off, by omega⟩)
      simp only [Exec.In, Exec.fp, h, List.mem_singleton] at h1 h2
      have := (sm_inj (h1.trans h2.symm)).2; omega
    have hzs : Sets W w.c off z := by
      rcases use hi (.inr hz.writes) hl with h | ⟨m, p, h⟩ | ⟨h, -⟩
      · exact h
      · exact (hz.fresh (((H.update h).modifies (Mode.upd_obj ..)).reads)).elim
      · exact (h hz.writes).elim
    obtain ⟨p, n0, n1, u, iz, n, g1, g2, g3, g4, g5, g6⟩ := id hzs
    refine hz.guarded H W.ha ⟨_, _, _, _, _, g6⟩ hl hn (fun {e} hi hm hl => ?_) init (by rw [hs2]; decide) fun hd e hr => ?_
    · rcases use hi hm hl with h | ⟨m, p, h⟩ | ⟨-, ⟨t, ht, i, j, sem, us, v, b, h, hu⟩, -⟩
      · exact .inl (one h hzs)
      · obtain ⟨a2, a3⟩ := arrives ⟨m, p, h⟩
        have hr := (H.update h).modifies (Mode.upd_obj ..)
        exact .inr ⟨hr.reads, a2, fun l => by rw [in_z, Exec.In, a3], .inl hr.writes⟩
      · rw [ht] at h
        have fp : W.H.SameFp e z := fun l => by rw [in_z]; unfold Exec.In Exec.fp; rw [h]; exact Iff.rfl
        rcases hu with rfl | ⟨rfl, o1, sc, rfl⟩
        · exact .inr ⟨by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR], by simp [Exec.obj, Exec.acc?, h, Op.obj, Cond.obj, Op.mapR], fp, .inr (.inr ⟨_, _, _, _, _, _, _, h⟩)⟩
        · exact .inr ⟨by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR], by simp [Exec.obj, Exec.acc?, h, Op.obj, Cond.obj, Op.mapR], fp, .inr (.inl ⟨_, _, _, _, _, _, _, _, h⟩)⟩
    · rw [hs1]
      rcases use hr.not_init hr.1 hr.2.1 with h | ⟨m, p, h⟩ | ⟨-, ⟨t, ht, i, j, sem, us, v, b, h, -⟩, -⟩
      · exact (mine h hr).elim
      · exact life hd h hr
      · exact (hr.2.2.2 (by rw [hs1]; unfold Exec.originCta; rw [h]; exact (cta_own h).trans ht)).elim
  · -- nobody but what sets it up
    have only : ∀ {e}, ¬W.H.IsInit e → W.H.IsMemOp e → W.H.In e (sm w.c o) → Sets W w.c off e := fun {e} hi hm hl => by
      rcases use hi hm hl with h | ⟨m, p, h⟩ | ⟨-, -, h⟩
      · exact h
      · exact (act ⟨e, .inl ⟨m, p, h⟩⟩).elim
      · exact (act h).elim
    by_cases h : ∃ e, ¬W.H.IsInit e ∧ W.H.IsMemOp e ∧ W.H.In e (sm w.c o)
    · obtain ⟨z, z1, z2, z3⟩ := h
      have hz := only z1 z2 z3
      obtain ⟨p, n0, n1, u, iz, n, _, _, _, _, _, g6⟩ := id hz
      exact Protected.lone W.ha z g6 (fun h1 h2 h3 => one (only h1 h2 h3) hz) init (by rw [hs2]; decide) fun hr => mine (only hr.not_init hr.1 hr.2.1) hr
    · have no : ∀ {e}, ¬W.H.IsInit e → W.H.IsMemOp e → W.H.In e (sm w.c o) → False := fun h1 h2 h3 => h ⟨_, h1, h2, h3⟩
      exact ⟨fun _ hw _ hi _ hl _ _ => (no hi (.inr hw) hl).elim, fun hr hi _ hl _ _ => (no hi (.inl hr) hl).elim, fun _ _ hi hm hl => (no hi hm hl).elim, fun _ _ _ hb hi _ hl => no hi (.inr hb.1) hl, fun _ _ hi hm hl => (no hi hm hl).elim, fun _ _ hr => (no hr.not_init hr.1 hr.2.1).elim, fun _ _ _ hw hi hl _ => (no hi (.inr hw) hl).elim⟩

variable (hx : (k.prog d).Executes W.runs W.H)
include hx

/-- **The words of the stages and of the accumulators are safe**, and each update waits for the phase before it. -/
theorem safe_stages : SafeMb W 205664 205776 := by
  have TN := told_all_right W
  refine ⟨fun c o h1 h2 => ?_, fun c o a h1 h2 hmb hl hpos => stage_window hl h1 h2 hmb hpos⟩
  -- which word an asked place is
  have place : ∀ {t : Thread k} {o' : Nat} {e : W.E}, t.1.val = c → W.AsksAt t o' e → W.H.In e (sm c o) → o' ≤ o ∧ o < o' + 8 := fun {t o' e} ht h hl => by
    obtain ⟨i, j, sem, u, v, b, hev, -⟩ := h
    unfold Exec.In Exec.fp at hl; rw [hev] at hl
    exact (mem_mb.1 hl).2
  by_cases hs : o < 205744
  · obtain ⟨w, w1, rfl, w3⟩ : ∃ w : SW, w.s < 5 ∧ w.c = c ∧ w.off ≤ o ∧ o < w.off + 8 := by
      by_cases h : o < 205704
      · exact ⟨⟨true, c, (o - 205664) / 8⟩, by simp only; omega, rfl, by simp only [SW.off, ite_true]; omega⟩
      · exact ⟨⟨false, c, (o - 205704) / 8⟩, by simp only; omega, rfl, by simp only [SW.off, Bool.false_eq_true, ite_false]; omega⟩
    refine ring_word_safe (P := stageP W) (stage_rules W) w3 (by unfold SW.off; split <;> omega) (by simp only [stageP]; split <;> rfl) (fun hl hi hw => stage_hit TN w1 hl w3 hi hw) (fun {e} hl hi hm hw => ?_)
      (fun ⟨_, _, h⟩ => (stage_arrives h).2.2) (fun h => stage_waits h) fun hd _ _ _ h hr => stage_life hx hd h hr
    obtain ⟨t, f, s, g1, ⟨g2, g3, g4⟩ | ⟨g2, g3, g4⟩⟩ := ring_asks hx hl h1 h2 hi hm hw
    · have h3 := place g1 g3 hl
      have h4 := word_is (f := f) (s := s) (w := w) g2 w1 h3 w3
      exact ⟨⟨t, g1, by rw [h4]; exact g3⟩, by rw [h4, ← g1]; exact g4⟩
    · exfalso
      have h3 := place g1 g3 hl
      unfold SW.offA at h3; split at h3 <;> omega
  · obtain ⟨w, w1, rfl, w3⟩ : ∃ w : SW, w.s < 2 ∧ w.c = c ∧ w.offA ≤ o ∧ o < w.offA + 8 := by
      by_cases h : o < 205760
      · exact ⟨⟨true, c, (o - 205744) / 8⟩, by simp only; omega, rfl, by simp only [SW.offA, ite_true]; omega⟩
      · exact ⟨⟨false, c, (o - 205760) / 8⟩, by simp only; omega, rfl, by simp only [SW.offA, Bool.false_eq_true, ite_false]; omega⟩
    refine ring_word_safe (P := accP W) (acc_rules W) w3 (by unfold SW.offA; split <;> omega) (by simp only [accP]; rfl) (fun hl hi hw => acc_hit w1 hl w3 hi hw) (fun {e} hl hi hm hw => ?_)
      (fun ⟨_, _, h⟩ => (acc_arrives h).2.2) (fun h => acc_waits h) fun hd _ _ _ h hr => acc_life hx hd h hr
    obtain ⟨t, f, s, g1, ⟨g2, g3, g4⟩ | ⟨g2, g3, g4⟩⟩ := ring_asks hx hl h1 h2 hi hm hw
    · exfalso
      have h3 := place g1 g3 hl
      simp only [SW.off] at h3; split at h3 <;> omega
    · have h3 := place g1 g3 hl
      have h4 := acc_is (f := f) (s := s) (w := w) g2 w1 h3 w3
      exact ⟨⟨t, g1, by rw [h4]; exact g3⟩, by rw [h4, ← g1]; exact g4⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.safe_stages
