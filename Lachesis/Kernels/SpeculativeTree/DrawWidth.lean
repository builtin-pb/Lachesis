import Kernels.SpeculativeTree.DrawMeasure
import Kernels.SpeculativeTree.FPAddAbs

/-! # Clipped proposals and positive jumps

The event of a hit forces a failure at the preceding proposal. This
already bounds its width even when some proposals run backward. -/

namespace Lachesis.SpeculativeTree.Draw
open MeasureTheory

set_option maxRecDepth 4096

variable {a b t u : Nat} {C : ℝ}

def pick (proposal : Nat → Nat) (y : Nat) (zs : List Nat) : Nat :=
  (zs.find? (fun z => below y (proposal z))).getD (zs.getLast?.getD 0)

theorem pick_one (proposal : Nat → Nat) (y z : Nat) : pick proposal y [z] = z := by
  unfold pick
  by_cases h : below y (proposal z) <;> simp [h]

theorem pick_cons (proposal : Nat → Nat) (y i j : Nat) (zs : List Nat) :
    pick proposal y (i::j::zs) =
      if below y (proposal i) then i else pick proposal y (j::zs) := by
  unfold pick
  by_cases h : below y (proposal i) <;> simp [h]

theorem below_min {x a b : Nat} (h : below x a) (h' : below x b) : below x (min a b) := by
  rw [min_def]; split <;> assumption

theorem value_min (ha : a < 0x7f800000) (hb : b < 0x7f800000) :
    value (min a b) = min (value a) (value b) := by
  rw [min_def,min_def,if_congr (value_le_iff ha hb) rfl rfl]; split <;> rfl

/-- For the second allowance the cap is at most one. -/
theorem clipped_add (ha : a < 0x7f800000) (hu : u < 0x7f800000) (hb : b < 0x7f800000)
    (h : value a + value u ≤ 2^120)
    (hC : value b/2^24 ≤ C ∨ (value b ≤ 1 ∧ min (value b) (1/2)/2^24 ≤ C)) :
    ∃ e : ℝ, |e| ≤ C ∧
      value (min b (fp .add a u)) = min (value b) (value a + value u + e) := by
  rw [value_min hb (unsigned_of_add ha hu h)]
  have hh := (unsigned_fin hb).2
  rcases le_total (value b) (value a + value u) with hs|hs
  · refine ⟨0,?_,by rw [add_zero,min_eq_left hs,min_eq_left (le_fp_add ha hu h hb hs)]⟩
    rw [abs_zero]
    rcases hC with hc|⟨_,hc⟩ <;> exact le_trans (by positivity) hc
  refine ⟨value (fp .add a u) - (value a + value u),?_,by rw [add_sub_cancel]⟩
  have he := (fp_add_rel (unsigned_fin ha) (unsigned_fin hu) h).2.2.trans
    (div_le_div_of_nonneg_right hs (by positivity))
  rcases hC with hc|⟨hl,hc⟩
  · exact he.trans hc
  refine le_trans ?_ hc
  rw [← min_div_div_right (by positivity : (0:ℝ) ≤ 2^24)]
  exact le_min he ((fp_add_abs_one ha hu (hs.trans hl)).trans (by norm_num))

private theorem width {x q e f g j : ℝ} (hq : 0 ≤ q)
    (ha : min C (x + e + f) ≤ value a)
    (hb : value b ≤ min C (x + q + g + j)) :
    max 0 (value b - value a) ≤ q + max 0 (g-e) + max 0 (-f) + max 0 j := by
  have hp : 0 ≤ q + max 0 (g-e) + max 0 (-f) + max 0 j := by positivity
  refine max_le hp ?_
  rcases le_total C (x + e + f) with h|h
  · rw [min_eq_left h] at ha
    linarith [hb.trans (min_le_left ..)]
  · rw [min_eq_right h] at ha
    linarith [hb.trans (min_le_right ..), le_max_right 0 (g-e),le_max_right 0 (-f),le_max_right 0 j]

open scoped Classical

theorem token_charge {A : Set Nat} {n i : Nat} {E : Set (Fin (n+1) → ℝ)}
    {x q e f g j : ℝ}
    (ht : 0 < value t) (hu : value t ≤ 2)
    (ha : a < 0x7f800000) (hb : b < 0x7f800000)
    (hq : 0 ≤ q) (hlo : min C (x + e + f) ≤ value a)
    (hhi : value b ≤ min C (x + q + g + j))
    (hE : ∀ u ∈ E, i ∈ A ∧ ¬below ((ideal u).scale t) a ∧ below ((ideal u).scale t) b) :
    value t * (uniforms n).real E ≤
      (if i ∈ A then q else 0) + max 0 (g-e) + max 0 (-f) + max 0 j := by
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi]
    exact (crossing ht hu ha hb (fun u h => (hE u h).2)).trans (width hq hlo hhi)
  · have h : E = ∅ := Set.eq_empty_of_forall_notMem fun u hu => hi (hE u hu).1
    rw [ite_eq_right hi,h,measureReal_empty,mul_zero]
    positivity

end Lachesis.SpeculativeTree.Draw
