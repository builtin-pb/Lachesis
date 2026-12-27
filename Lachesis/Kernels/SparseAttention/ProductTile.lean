import Kernels.SparseAttention.Normalize
import Kernels.SparseAttention.Chain

/-! # One tile of the numerator

Charge bf16 conversion and accumulation separately. The weight error is
paid against the exact absolute product, including for negative values.
Only an absolute allowance remains at a masked or underflowed weight. -/

namespace Lachesis.SparseAttention.Product
open Lachesis.Float (f32 bf16)
open Finset (range)
local notation "f[" x "]" => value f32 x
local notation "b[" x "]" => value bf16 x

private theorem rounded {p a : Nat} {T Z : ℝ}
    (ht : 0 ≤ T) (hz : 0 ≤ Z)
    (hp : (f32.ex false p).fin = true ∧ |f[p]| ≤ 100 ∧
      |f[p] - Z| ≤ (0.000010*T + 0.0000015)*Z + 1/2^145)
    (ha : Half p a) :
    (bf16.ex false a).fin = true ∧ |b[a]| ≤ 101 ∧
    |b[a] - Z| ≤ (0.00391 + T/90000)*Z + 1/2^133 := by
  obtain ⟨fa, he, -⟩ := ha.error hp.1 (hp.2.1.trans (by norm_num))
  have he' := he.trans (max_le_add_of_nonneg (by positivity) (by positivity))
  refine ⟨fa, ?_, (abs_sub_le _ f[p] _).trans ?_⟩
  · linarith only [abs_sub_abs_le_abs_sub b[a] f[p], he', hp.2.1]
  · have hs := abs_sub_abs_le_abs_sub f[p] Z
    rw [abs_of_nonneg hz] at hs
    linarith only [hs, hp.2.2, he', hz, mul_nonneg ht hz]

/-- Four consecutive instructions, starting from a rescaled accumulator.
`Z` is already translated by the current center. -/
theorem tile {p a v : Nat → Nat} {Z : Nat → ℝ} {c w : Nat} {T m : ℝ}
    (ht : 0 ≤ T) (hT : T ≤ 1024) (hm : 1/2^100 ≤ m)
    (hz : ∀ j < 64, 0 ≤ Z j ∧ Z j ≤ 100)
    (hp : ∀ j < 64, (f32.ex false (p j)).fin = true ∧ |f[p j]| ≤ 100 ∧
      |f[p j] - Z j| ≤ (0.000010*T + 0.0000015)*Z j + 1/2^145)
    (ha : ∀ j < 64, Half (p j) (a j))
    (hv : ∀ j < 64, finiteSmall (v j) ∧ |b[v j]| ≤ m)
    (hc : (f32.ex false c).fin = true ∧ |f[c]| ≤ 2^125)
    (prod : Chain 4 a v c w) :
    let q := ∑ j ∈ range 64, Z j * b[v j]
    let u := ∑ j ∈ range 64, Z j * |b[v j]|
    let s := ∑ j ∈ range 64, Z j
    (f32.ex false w).fin = true ∧ |f[w]| ≤ |f[c]| + 2^29 ∧
    |q| ≤ u ∧ u ≤ s*m ∧ s ≤ 6400 ∧
    |f[w] - (f[c]+q)| ≤ 0.0000025*|f[c]| + (0.00393 + T/90000)*u + m/2^25 := by
  intro q u s
  let P := fun j => b[a j] * b[v j]
  let Q := fun j => Z j * b[v j]
  have ea (j) (hj : j < 64) := rounded ht (hz j hj).1 (hp j hj) (ha j hj)
  have hu : ∑ j ∈ range 64, |Q j| = u := by
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold Q
    rw [abs_mul, abs_of_nonneg (hz j (Finset.mem_range.mp hj)).1]
  have hq : |q| ≤ u := (Finset.abs_sum_le_sum_abs Q (range 64)).trans_eq hu
  have ue := (abs_nonneg _).trans hq
  have hs : (∑ j ∈ range 64, |P j - Q j|) ≤ (0.00391 + T/90000)*u + m/2^127 := by
    have point (j) (hj : j ∈ range 64) :
        |P j - Q j| ≤ (0.00391 + T/90000)*(Z j * |b[v j]|) + m/2^133 := by
      have h := Finset.mem_range.mp hj
      unfold P Q
      rw [← sub_mul, abs_mul]
      linarith only [mul_le_mul_of_nonneg_right (ea j h).2.2 (abs_nonneg b[v j]), (hv j h).2]
    refine (Finset.sum_le_sum point).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    unfold u
    ring
  have size : (∑ j ∈ range 64, |P j|) ≤ 1.02*u + m/2^127 := by
    have h : ∀ j ∈ range 64, |P j| - |Q j| ≤ |P j - Q j| :=
      fun j _ => abs_sub_abs_le_abs_sub _ _
    have he := (Finset.sum_le_sum h).trans hs
    rw [Finset.sum_sub_distrib, hu] at he
    linarith only [he, ue, mul_le_mul_of_nonneg_right hT ue]
  have bound : (∑ j ∈ range 64, |P j|) ≤ 2^29 := by
    have point (j) (hj : j ∈ range 64) : |P j| ≤ 101 * 2^16 := by
      have h := Finset.mem_range.mp hj
      unfold P
      rw [abs_mul]
      exact mul_le_mul (ea j h).2.1 (hv j h).1.2 (abs_nonneg _) (by norm_num)
    exact (Finset.sum_le_sum point).trans (by norm_num)
  obtain ⟨fw, sw, ew⟩ := prod.error (by decide)
    (fun j hj => ⟨(ea j hj).1, (ea j hj).2.1.trans (by norm_num)⟩)
    (fun j hj => (hv j hj).1) hc
  change |f[w]| ≤ |f[c]| + ∑ j ∈ range 64, |P j| at sw
  change |f[w] - (f[c] + ∑ j ∈ range 64, P j)| ≤
    10 * (↑(4:Nat):ℝ) / 2^24 * (|f[c]| + ∑ j ∈ range 64, |P j|) + ↑(4:Nat)/2^130 at ew
  push_cast at ew
  refine ⟨fw, sw.trans (add_le_add le_rfl bound), hq, ?_, ?_, ?_⟩
  · unfold s
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hv _ (Finset.mem_range.mp hj)).2
      (hz _ (Finset.mem_range.mp hj)).1
  · exact (Finset.sum_le_sum (s := range 64) (fun j hj => (hz j (Finset.mem_range.mp hj)).2)).trans
      (by norm_num)
  · refine (abs_sub_le _ (f[c] + ∑ j ∈ range 64, P j) _).trans ?_
    rw [add_sub_add_left_eq_sub]
    have he : |(∑ j ∈ range 64, P j)-q| ≤ (0.00391 + T/90000)*u + m/2^127 := by
      change |(∑ j ∈ range 64, P j) - ∑ j ∈ range 64, Q j| ≤ _
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans hs
    linarith only [ew, he, size, ue, hm, abs_nonneg f[c]]

end Lachesis.SparseAttention.Product
