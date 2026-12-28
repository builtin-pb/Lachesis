import Kernels.FA4Backward.Stable
import Kernels.FA4Backward.Partition

/-! # Combining an arbitrary reduction order with the local estimates -/

namespace Lachesis.Backward
open FA4Causal (value)
open Lachesis.Float (f32 bf16)
open Lachesis.Backward.Partition

theorem accurate {c : Call} {a : Front.KLaunch} {y : Cell} {w : Nat → Nat}
    (hc : c.Sizes) (hy : y.Valid c)
    (localBound : Moderate c a y → InRange c y w ∧
      ∀ p ∈ labels c y, |value f32 (w p)| ≤ magnitude c a y p ∧
        |value f32 (w p) - terms c y p (product c a y)| ≤ localError c a y p) :
    Accurate c a y w := by
  intro hm
  obtain ⟨rng,hw⟩ := localBound hm
  refine ⟨rng,hw,fun π hp z hz => ?_⟩
  have h := ((stable c a y w rng π hp).2.2 z hz).2
  let s := total c y fun p => value f32 (w p)
  have hs : |s - unscaled c a y| ≤ total c y (localError c a y) := by
    unfold s
    rw [unscaled_eq hc hy a, total_range, total_range, total_range, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => (hw p hp).2)
  have hb : mass c y w ≤ total c y (magnitude c a y) := by
    rw [mass, total_range, total_range]
    exact Finset.sum_le_sum fun p hp => (hw p hp).1
  have hm' : 0 ≤ rounding c y := by
    unfold rounding
    refine mul_nonneg (abs_nonneg _) (sub_nonneg.mpr ?_)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by unfold u; norm_num)) (by unfold v; norm_num)
  have ht : |post y.x * s - gradient c a y| ≤
      |post y.x - scale y.x| * |unscaled c a y| + |post y.x| * total c y (localError c a y) := by
    rw [gradient, add_comm, ← abs_mul]
    have diff : post y.x * s - scale y.x * unscaled c a y =
        post y.x * (s - unscaled c a y) + (post y.x - scale y.x) * unscaled c a y := by ring
    rw [diff]
    apply (abs_add_le ..).trans
    apply add_le_add_left
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  rw [bound_eq hc hy a]
  exact h.trans (add_le_add_left (add_le_add ht (mul_le_mul_of_nonneg_left hb hm')) _)

end Lachesis.Backward

#print axioms Lachesis.Backward.accurate
