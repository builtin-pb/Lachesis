import Kernels.SpeculativeTree.FPCuts
import Kernels.SpeculativeTree.WalkMeasure

/-! # Width of an interval of rounded thresholds

The two endpoints both move down on rounding. The upper endpoint moves
at least as far as the lower. Reserve one tail for the first omitted cut,
which can be the total itself. Nothing about the fallback on that tail
is needed. -/

namespace Lachesis.SpeculativeTree
open MeasureTheory
open Lachesis.Float (f32)

namespace Draw

variable {n t a b : Nat} {E F G : Set (Fin (n+1) → ℝ)} {L U : ℝ}

theorem split (h : E ⊆ F ∪ G) :
    (uniforms n).real E ≤ (uniforms n).real F + (uniforms n).real G :=
  (measureReal_mono h).trans (measureReal_union_le _ _)

private theorem interval (ht : 0 < value t)
    (h : ∀ u ∈ E, u (Fin.last n) ∈ Set.Ico 0 1 →
      value t * u (Fin.last n) ∈ Set.Icc L U) :
    value t * (uniforms n).real E ≤ max 0 (U-L) := by
  let S := (Set.Ico (0:ℝ) 1)ᶜ ∪ Set.Icc (L/value t) (U/value t)
  have hs : E ⊆ {u | u (Fin.last n) ∈ S} := by
    intro u hu
    by_cases hx : u (Fin.last n) ∈ Set.Ico 0 1
    · obtain ⟨hl,hr⟩ := h u hu hx
      rw [mul_comm] at hl hr
      exact .inr ⟨(div_le_iff₀ ht).mpr hl, (le_div_iff₀ ht).mpr hr⟩
    · exact .inl hx
  have hS : S ∩ Set.Ico 0 1 ⊆ Set.Icc (L/value t) (U/value t) :=
    fun _ hx => hx.1.resolve_left (fun hc => hc hx.2)
  have hm := measureReal_mono (μ := uniforms n) hs
  rw [coin_real (Fin.last n) (measurableSet_Ico.compl.union measurableSet_Icc)] at hm
  have h' := hm.trans (measureReal_mono (μ := volume) hS)
  rw [Real.volume_real_Icc, ← sub_div, max_comm] at h'
  refine (mul_le_mul_of_nonneg_left h' ht.le).trans ?_
  rw [mul_max_of_nonneg _ _ ht.le,mul_zero,mul_div_cancel₀ _ ht.ne']

private theorem threshold (ht : 0 < value t) (hu : value t ≤ 2)
    (ha : a < 0x7f800000) {u : Fin (n+1) → ℝ} (hx : u (Fin.last n) ∈ Set.Ico 0 1) :
    (value t * u (Fin.last n) < value a - halfGap a → below ((ideal u).scale t) a) ∧
    (below ((ideal u).scale t) a → value t * u (Fin.last n) ≤ value a - halfGap a) :=
  round_cut (mul_nonneg ht.le hx.1)
    ((mul_le_of_le_one_right ht.le hx.2.le).trans (hu.trans (by norm_num))) ha

theorem crossing (ht : 0 < value t) (hu : value t ≤ 2)
    (ha : a < 0x7f800000) (hb : b < 0x7f800000)
    (hE : ∀ u ∈ E, ¬below ((ideal u).scale t) a ∧ below ((ideal u).scale t) b) :
    value t * (uniforms n).real E ≤ max 0 (value b - value a) := by
  rcases le_or_gt (value a) (value b) with h|h
  · refine (interval (E := E) (L := value a - halfGap a) (U := value b - halfGap b) ht ?_).trans
      (max_le_max le_rfl (by linarith [halfGap_mono ha hb h]))
    intro u h hx
    obtain ⟨hl,hh⟩ := hE u h
    exact ⟨not_lt.mp (mt (threshold ht hu ha hx).1 hl), (threshold ht hu hb hx).2 hh⟩
  · rw [max_eq_left (sub_nonpos.mpr h.le)]
    suffices value t * (uniforms n).real E ≤ max 0 ((0:ℝ)-0) by simpa using this
    apply interval ht
    intro u h' hx
    obtain ⟨hl,hh⟩ := hE u h'
    have hw : (ideal u).scale t < 0x7f800000 := rounded_unsigned (mul_nonneg ht.le hx.1)
      ((mul_le_of_le_one_right ht.le hx.2.le).trans (hu.trans (by norm_num)))
    rw [below_iff (unsigned_fin hw).1 (unsigned_fin ha).1] at hl
    rw [below_iff (unsigned_fin hw).1 (unsigned_fin hb).1] at hh
    exact (hl (hh.trans h)).elim

theorem tail (ht : 0 < value t) (hu : value t ≤ 2) (hb : b < 0x7f800000)
    (hle : value b ≤ value t) :
    value t * (uniforms n).real {u | ¬below ((ideal u).scale t) b} ≤
      value t - value b + value t / 2^24 + 1/2^150 := by
  refine (interval (L := value b - halfGap b) (U := value t) ht ?_).trans
    (max_le (by linarith) (by linarith [(halfGap_bound hb).2]))
  intro u hu' hx
  exact ⟨not_lt.mp (mt (threshold ht hu hb hx).1 hu'), mul_le_of_le_one_right ht.le hx.2.le⟩

end Draw
end Lachesis.SpeculativeTree
