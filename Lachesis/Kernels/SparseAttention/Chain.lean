import Kernels.SparseAttention.Spec
import Proofs.Kit.Value.Dot

/-!
# The two BF16 products

Use the same induction for the 18 instructions of a partial score and the four
of an output update. As in `FA4Causal.CloseChain`, each instruction gets the
sum of the magnitudes over the entire chain as its budget. Here subnormals
cost a fixed additive error, including when the exact sum vanishes.
-/

namespace Lachesis.SparseAttention
open Numerics
open Lachesis.Float (bf16 f32)
open Finset (range)
set_option maxRecDepth 2048

private theorem in_chunk {a : Nat → Nat} {j : Nat}
    (ha : ∀ i < 16 * (j + 1), finiteSmall (a i)) :
    ∀ w ∈ (List.range 16).map fun i => a (16 * j + i), Operand bf16 w := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  have h := ha (16 * j + i) (by have := List.mem_range.mp hi; omega)
  exact ⟨h.1, h.2⟩

private theorem split_sum (j : Nat) (x : Nat → ℝ) :
    ∑ i ∈ range (16 * (j + 1)), x i =
      (∑ i ∈ range (16 * j), x i) + ∑ i ∈ range 16, x (16 * j + i) := by
  rw [Nat.mul_succ, Finset.sum_range_add]

/-- A subnormal operand uses the raw exponent −126 for alignment.
Even with the other operand at 2¹⁶ this costs at most 2⁻¹¹⁰. -/
private theorem raw_bound {x y : ℝ} (hx : |x| ≤ 2^16) (hy : |y| ≤ 2^16) :
    Numerics.place bf16 x * Numerics.place bf16 y ≤ |x * y| + 1/2^110 := by
  unfold Numerics.place
  rw [abs_mul, show (2 : ℝ) ^ (1 - (bf16.exponentBias : ℤ)) = 1/2^126 by
    change (2 : ℝ) ^ (-126 : ℤ) = _; norm_num]
  rcases max_choice |x| (1/2^126) with h|h <;> rw [h] <;>
    rcases max_choice |y| (1/2^126) with k|k <;> rw [k] <;>
    linarith only [hx, hy, mul_nonneg (abs_nonneg x) (abs_nonneg y)]

/-- The magnitude never grows beyond the incoming magnitude plus the sum
of absolute products. Each step costs at most ten units of f32 roundoff
times this bound, plus the allowance for subnormal operands. -/
theorem Chain.error {n c w : Nat} {a b : Nat → Nat} (h : Chain n a b c w) (hn : n ≤ 18)
    (ha : ∀ i < 16 * n, finiteSmall (a i)) (hb : ∀ i < 16 * n, finiteSmall (b i))
    (hc : (f32.ex false c).fin = true ∧ |value f32 c| ≤ 2^125) :
    let p := fun i => value bf16 (a i) * value bf16 (b i)
    let A := |value f32 c| + ∑ i ∈ range (16 * n), |p i|
    (f32.ex false w).fin = true ∧ |value f32 w| ≤ A ∧
      |value f32 w - (value f32 c + ∑ i ∈ range (16 * n), p i)| ≤
        10 * (n : ℝ) / 2^24 * A + n / 2^130 := by
  obtain ⟨r, rfl, rfl, hr⟩ := h
  intro p A
  have low : (2 : ℝ)^(-126 : ℤ) ≤ A + 1/2^110 := by
    have hA : 0 ≤ A := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rw [show (2 : ℝ)^(-126 : ℤ) = 1/2^126 by norm_num]
    linarith only [hA]
  have key : ∀ j ≤ n, (f32.ex false (r j)).fin = true ∧
      |value f32 (r j)| ≤ 2^125 + j * 2^36 ∧
      |value f32 (r j)| ≤ |value f32 (r 0)| + ∑ i ∈ range (16 * j), |p i| ∧
      |value f32 (r j) - (value f32 (r 0) + ∑ i ∈ range (16 * j), p i)| ≤
        10 * (j : ℝ) / 2^24 * A + j / 2^130 := by
    intro j
    induction j with
    | zero => intro _; exact ⟨hc.1, by simpa using hc.2, by simp, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨hf, hn', hm, he⟩ := ih (by omega)
      have hj' : (j : ℝ) ≤ 18 := by exact_mod_cast (by omega : j ≤ 18)
      have hsub : (∑ i ∈ range (16 * (j + 1)), |p i|) ≤ ∑ i ∈ range (16 * n), |p i| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => abs_nonneg _
      rw [split_sum] at hsub
      obtain ⟨d, hd, hf', hd', hm', he'⟩ := dot_error (f := bf16)
        (a := ⟨_, operand_length (elem := fun i => a (16 * j + i))⟩)
        (b := ⟨_, operand_length (elem := fun i => b (16 * j + i))⟩) (c := r j)
        (by decide) (in_chunk fun i hi => ha i (by omega)) (in_chunk fun i hi => hb i (by omega))
        ⟨hf, hn'.trans (by linarith only [hj'])⟩
      obtain rfl := (hr j (by omega)).2 d hd
      simp only [List.zip_map', List.map_map, Function.comp_def,
        ← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at hd' hm' he'
      change (∑ i ∈ range 16, |p (16 * j + i)|) ≤ _ at hd'
      change |value f32 (r (j + 1))| ≤ |value f32 (r j)| + ∑ i ∈ range 16, |p (16 * j + i)| at hm'
      have hw : |value f32 (r j)| + ∑ i ∈ range 16, |p (16 * j + i)| ≤ A + 1/2^110 := by
        unfold A; linarith only [hm, hsub]
      have hδ : |value f32 (r (j + 1)) - (value f32 (r j) + ∑ i ∈ range 16, p (16 * j + i))| ≤
          16 * (A + 1/2^110) / 2^25 + (A + 1/2^110) / 2^23 := by
        refine he' _ _ hw le_rfl fun pair hpair _ _ => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hpair
        have hi' : 16 * j + i < 16 * n := by have := List.mem_range.mp hi; omega
        refine ⟨low, (raw_bound (ha _ hi').2 (hb _ hi').2).trans ?_⟩
        have hs : |p (16 * j + i)| ≤ ∑ k ∈ range (16 * n), |p k| :=
          Finset.single_le_sum (f := fun k => |p k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hi')
        exact add_le_add (hs.trans (le_add_of_nonneg_left (abs_nonneg _))) le_rfl
      rw [split_sum, split_sum]
      refine ⟨hf', ?_, by linarith only [hm, hm'], ?_⟩
      · push_cast; linarith only [hn', hm', hd']
      · refine (abs_sub_le _ (value f32 (r j) + ∑ i ∈ range 16, p (16 * j + i)) _).trans ?_
        rw [← add_assoc (value f32 (r 0)), add_sub_add_right_eq_sub]
        push_cast; linarith only [hδ, he]
  obtain ⟨hf, -, hm, he⟩ := key n le_rfl
  exact ⟨hf, hm, he⟩

end Lachesis.SparseAttention
