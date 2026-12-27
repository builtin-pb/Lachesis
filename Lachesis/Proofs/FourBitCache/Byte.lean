import Proofs.FourBitCache.Uniform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # The law of one coordinate

The fine phase only permutes the bytes. Doubling the number of midpoints
adds a fair sign times the half-separation. The cosh estimate charges exactly
the increase in variance, with no loss at any of the eight doublings. -/

namespace Dither
open MeasureTheory ProbabilityTheory Real
open scoped Fin.CommRing NNReal
noncomputable section

def mid {n : ℕ} (i : Fin n) : ℝ := (n - 1 - 2 * (i.val : ℝ)) / 512

private def energy (n : ℕ) : ℝ := ((n : ℝ)^2 - 1) / (3 * 512^2)

private lemma double_grid (n : ℕ) (f : ℝ → ℝ) :
    (∑ i : Fin (n+n), f (mid i)) =
      ∑ i : Fin n, (f (mid i + n/512) + f (mid i - n/512)) := by
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mid, Fin.val_castAdd, Fin.val_natAdd, Nat.cast_add]
  congr 2 <;> ring

private lemma moments (k : ℕ) :
    let n := 2 ^ k
    (∑ i : Fin n, mid i) = 0 ∧
    (∑ i : Fin n, mid i ^ 2) = n * energy n ∧
    ∀ t : ℝ, (∑ i : Fin n, exp (t * mid i)) ≤ n * exp (energy n * t ^ 2 / 2) := by
  induction k with
  | zero => simp [mid, energy]
  | succ k ih =>
    rw [pow_succ, mul_two]
    let n := 2^k
    obtain ⟨h,h2,hg⟩ := ih
    have he : energy (n+n) = energy n + ((n:ℝ)/512)^2 := by
      unfold energy; push_cast; ring
    constructor
    · rw [double_grid n (fun x => x)]
      simp_rw [show ∀ x a : ℝ, (x+a)+(x-a) = x+x by intros; ring]
      rw [Finset.sum_add_distrib, h, add_zero]
    constructor
    · rw [double_grid n (fun z => z^2)]
      simp_rw [show ∀ x a : ℝ, (x+a)^2 + (x-a)^2 = 2*x^2 + 2*a^2 by intros; ring]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, h2, he, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add]
      ring
    · intro t
      rw [double_grid n (fun z => exp (t*z))]
      let a := t * (n / 512 : ℝ)
      calc
        _ = (∑ i : Fin n, exp (t * mid i)) * (2 * cosh a) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_add, mul_sub, exp_add, sub_eq_add_neg, exp_add, cosh_eq]
          unfold a
          ring
        _ ≤ (n * exp (energy n * t^2/2)) * (2 * exp (a^2/2)) := by
          have := cosh_pos a
          gcongr
          · exact hg t
          · exact cosh_le_exp_half_sq a
        _ = _ := by
          rw [he, Nat.cast_add, mul_mul_mul_comm, ← exp_add]
          unfold a n
          ring_nf

lemma byteMoments :
    (∫ i : Fin 256, mid i ∂uniform _) = 0 ∧
    (∫ i : Fin 256, mid i ^ 2 ∂uniform _) = variance ∧
    HasSubgaussianMGF (@mid 256) (⟨variance, by norm_num [variance]⟩ : ℝ≥0) (uniform _) := by
  have h : (∑ i : Fin 256, mid i) = 0 ∧
      (∑ i : Fin 256, mid i ^ 2) = 256 * variance ∧
      ∀ t, (∑ i : Fin 256, exp (t * mid i)) ≤ 256 * exp (variance * t^2/2) := by
    have hh := moments 8
    have he : energy 256 = variance := by norm_num [variance, energy]
    norm_num only [Nat.reducePow, Nat.cast_ofNat, he] at hh
    exact hh
  refine ⟨by rw [average, h.1, zero_div], ?_, fun _ => Integrable.of_finite, fun t => ?_⟩
  · rw [average, h.2.1, Fintype.card_fin, Nat.cast_ofNat]
    ring
  · rw [mgf, average, Fintype.card_fin, Nat.cast_ofNat, div_le_iff₀ (by norm_num), mul_comm]
    exact h.2.2 t

def rotateByte (x : Input) (j : Coord) : Equiv.Perm (Fin 256) :=
  Equiv.addLeft ((phase x j - 128 : ℤ) : Fin 256)

/-- The decoder's error about the fine grid, in physical units. -/
lemma decode_error (x : Input) (d : Bytes) (j : Coord) :
    decode (step x) (encode x d) d j - snap x j = step x * mid (rotateByte x j (d j)) := by
  let z := phase x j + ((d j).val : ℤ) - 128
  have hr : ((rotateByte x j (d j)).val : ℤ) = z % 256 := by
    have h : rotateByte x j (d j) = (z : Fin 256) := by
      change ((phase x j - 128 : ℤ) : Fin 256) + d j = _
      unfold z
      rw [show phase x j + ((d j).val : ℤ) - 128 =
        phase x j - 128 + (d j).val by ring, Int.cast_add, Int.cast_natCast, Fin.cast_val_eq_self]
    rw [h, Fin.val_intCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    rfl
  have hh : ((rotateByte x j (d j)).val : ℝ) = (phase x j : ℝ) + (d j).val - 128 -
      256 * ((z / 256 : ℤ) : ℝ) := by
    exact_mod_cast (show ((rotateByte x j (d j)).val : ℤ) = phase x j + (d j).val - 128 -
      256 * (z / 256) by rw [hr, Int.emod_def])
  simp only [decode, snap, WithLp.ofLp_toLp, mid, hh, encode, Nat.cast_ofNat, Int.cast_add,
    Int.cast_ofNat]
  unfold z
  ring

end
end Dither
