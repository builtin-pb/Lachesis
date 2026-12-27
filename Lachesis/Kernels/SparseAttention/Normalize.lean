import Kernels.SparseAttention.Expo

/-! # Normalization of a nonempty row

Account for the same denominator in the numerator and denominator errors
before charging the approximate reciprocal, multiplication and bf16 store. -/

namespace Lachesis.SparseAttention
open Lachesis.Float (bf16 f32)
local notation "v[" x "]" => value f32 x
set_option maxRecDepth 4096

/-- The scalar bf16 conversion used both for weights and at output.
As in FA4Causal.CloseSum, the gap at zero rules out a spurious nonzero. -/
theorem Half.error {x w : Nat} (h : Half x w) (hf : (f32.ex false x).fin = true)
    (hb : |v[x]| ≤ 2^127) :
    (bf16.ex false w).fin = true ∧ |value bf16 w - v[x]| ≤ max (|v[x]|/2^8) (1/2^134) ∧
    (0 ≤ v[x] → 0 ≤ value bf16 w) ∧ (v[x] = 0 → value bf16 w = 0) := by
  obtain ⟨u, hu⟩ := Float.Fmt.decode_fin hf
  have he : f32.ex false x = .num (f32.model x).signBit u.sig.natAbs 1 (u.exp - u.frac) := by
    rw [Float.Fmt.ex, hu]; rfl
  unfold value at hb
  rw [he] at hb
  obtain ⟨z, hr, fz, ez, hn⟩ := Float.bf16_nearest _ (by decide : 0 < 1) hb
  rw [← he] at hr ez hn
  have hw : w = z := by
    simpa [Half, AluOp.gives, AluOp.unspec, AluOp.apply, AluOp.lanes,
      CvtSrc.bits, CvtSrc.ex, cvtFtz, hr, -Nat.reducePow] using h
  subst z
  refine ⟨fz, ez, hn, fun hz => ?_⟩
  rcases Float.Fmt.gap fz with g | g
  · exact g
  · change |value bf16 w - v[x]| ≤ max (|v[x]|/2^8) (1/2^134) at ez
    change (2 : ℝ) ^ (1 - (127 : ℤ) - (7 : ℤ)) ≤ |value bf16 w| at g
    rw [hz, sub_zero, abs_zero] at ez
    norm_num at ez g
    linarith only [ez, g]

private theorem ratio {u c T M A Z m : ℝ}
    (ht : 0 ≤ T) (hT : T ≤ 1024) (hz : 1/2 ≤ Z)
    (ha : 0 ≤ A) (hM : |M| ≤ A) (hm : 0 ≤ m) (hu : 0 < u)
    (hd : |u-Z| ≤ (T/40000 + 1/8192)*Z)
    (hn : |c-M*Z| ≤ ((0.0043 + T/39000)*A + m/2^12)*Z) :
    |c/u-M| ≤ (0.00456 + T/19000)*A + 0.000252*m := by
  have hZ : 0 ≤ Z := by linarith only [hz]
  have hzu : Z ≤ 1.03*u := by
    linarith only [(abs_sub_le_iff.mp hd).2, mul_le_mul_of_nonneg_right hT hZ, hZ]
  have he : |M*Z-M*u| ≤ A*((T/40000 + 1/8192)*Z) := by
    rw [← mul_sub, abs_mul, abs_sub_comm Z u]
    exact mul_le_mul hM hd (abs_nonneg _) ha
  rw [show c/u-M = (c-M*u)/u by field_simp, abs_div, abs_of_pos hu, div_le_iff₀ hu]
  refine (abs_sub_le c (M*Z) (M*u)).trans ?_
  have hau := mul_nonneg ha hu.le
  have haz := mul_le_mul_of_nonneg_left hzu ha
  linarith only [hn, he, haz, mul_le_mul_of_nonneg_left haz ht,
    mul_le_mul_of_nonneg_left hzu hm, hau, mul_nonneg ht hau, mul_nonneg hm hu.le]

/-- `M` is the target mean, `A` the weighted absolute mean and `m` a
bound on absolute values with a floor to cover subnormal roundings. -/
theorem normalize {u c r y o : Nat} {T M A Z m : ℝ}
    (ht : 0 ≤ T) (hT : T ≤ 1024) (hz : 1/2 ≤ Z)
    (ha : 0 ≤ A) (hM : |M| ≤ A) (hm : 1/2^100 ≤ m) (ham : A ≤ m)
    (fu : (f32.ex false u).fin = true) (hl : 1/2 ≤ v[u]) (hu : v[u] ≤ 2^20)
    (hd : |v[u]-Z| ≤ (T/40000 + 1/8192)*Z)
    (fc : (f32.ex false c).fin = true) (hc : |v[c]| ≤ 2^40)
    (hn : |v[c]-M*Z| ≤ ((0.0043 + T/39000)*A + m/2^12)*Z)
    (hr : Float.Holds (.div false) false [one,u] r) (hy : G .mul [c,r] y) (ho : Half y o) :
    (bf16.ex false o).fin = true ∧
    |value bf16 o - M| ≤ (9/2^10 + T/2^14)*A + m/2^11 := by
  have up : 0 < v[u] := by linarith only [hl]
  have eq := ratio ht hT hz ha hM (ha.trans ham) up hd hn
  have htA := mul_le_mul_of_nonneg_right hT ha
  have hq : |v[c]/v[u]| ≤ 1.062*m := by
    linarith only [abs_sub_abs_le_abs_sub (v[c]/v[u]) M, eq, hM, htA, ham, ha]
  obtain ⟨fr, rp, er⟩ := div_error hr fu hl hu
  have sr : |v[r]| ≤ 3 := by
    have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1/2) hl
    rw [one_div v[u]] at hi
    rw [abs_of_pos rp]
    linarith only [hi, (abs_le.mp er).2]
  have sp : |v[c]*v[r]| ≤ 2^42 := by
    rw [abs_mul]
    exact (mul_le_mul hc sr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fy, ey, -⟩ := Float.f32_mul hy fc fr (sp.trans (by norm_num))
  change |v[y] - v[c]*v[r]| ≤ max (|v[c]*v[r]|/2^24) (1/2^150) at ey
  have ey' := ey.trans (max_le_add_of_nonneg (by positivity) (by positivity))
  have sy : |v[y]| ≤ 2^127 := by
    linarith only [abs_sub_abs_le_abs_sub v[y] (v[c]*v[r]), ey', sp]
  have ep : |v[c]*v[r] - v[c]/v[u]| ≤ 1/2^21 * |v[c]/v[u]| := by
    rw [div_eq_mul_inv, ← mul_sub, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr up)]
    linarith only [mul_le_mul_of_nonneg_left er (abs_nonneg v[c])]
  have em : |v[y] - v[c]/v[u]| ≤ 0.000001*m := by
    refine (abs_sub_le _ (v[c]*v[r]) _).trans ?_
    linarith only [abs_sub_abs_le_abs_sub (v[c]*v[r]) (v[c]/v[u]), ep, ey', hq, hm]
  have ex : |v[y]-M| ≤ (0.00456 + T/19000)*A + 0.000253*m := by
    refine (abs_sub_le _ (v[c]/v[u]) _).trans ?_
    linarith only [em, eq]
  have sx : |v[y]| ≤ 1.059*A + 0.000253*m := by
    linarith only [abs_sub_abs_le_abs_sub v[y] M, ex, hM, htA, ha]
  obtain ⟨fo, eo, -⟩ := ho.error fy sy
  have eo' := eo.trans (max_le_add_of_nonneg (by positivity) (by positivity))
  refine ⟨fo, (abs_sub_le _ v[y] _).trans ?_⟩
  linarith only [eo', sx, ex, ha, mul_nonneg ht ha, hm]

end Lachesis.SparseAttention

#print axioms Lachesis.SparseAttention.normalize
