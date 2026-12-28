import Kernels.FA4Causal.CloseChain

/-! # Tensor products of two different lengths

The chunk induction of FA4Causal.CloseChain, parameterized by the actual
number of instructions. The QK score costs twelve Blackwell dots, PV four.
In the latter, a zero weight contributes nothing. We charge V against the
column maximum only for weights that are nonzero. -/

namespace Lachesis.FA4SplitContext
open Numerics
open FA4Causal (value Dots)
open Lachesis.Float (bf16 f32 Term)
open Finset (range)

set_option maxRecDepth 4096

def Products (n : Nat) (a b : Nat → Nat) (c w : Nat) : Prop :=
  ∃ r : Nat → Nat, r 0 = c ∧ r n = w ∧ ∀ i < n, Dots (fun e => a (16 * i + e)) (fun e => b (16 * i + e)) (r i) (r (i + 1))

private theorem in_chunk {a : Nat → Nat} {j : Nat} (ha : ∀ i < 16 * (j + 1), Operand bf16 (a i)) : ∀ w ∈ (List.range 16).map fun i => a (16 * j + i), Operand bf16 w := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  exact ha _ (by have := List.mem_range.mp hi; omega)

private theorem split_sum (j : Nat) (x : Nat → ℝ) : ∑ i ∈ range (16 * (j + 1)), x i = (∑ i ∈ range (16 * j), x i) + ∑ i ∈ range 16, x (16 * j + i) := by
  rw [Nat.mul_succ, Finset.sum_range_add]

theorem Products.error {n : Nat} {a b : Nat → Nat} {c w : Nat} {S R : ℝ} (h : Products n a b c w) (hn : n ≤ 12) (hS : (2 : ℝ) ^ (-126 : ℤ) ≤ S)
    (ha : ∀ i < (16 * n), Operand bf16 (a i)) (hb : ∀ i < (16 * n), Operand bf16 (b i)) (hc : (f32.ex false c).fin = true ∧ |value f32 c| ≤ 2 ^ 125)
    (hs : |value f32 c| + ∑ i ∈ range (16 * n), |value bf16 (a i) * value bf16 (b i)| ≤ S) (hR : 0 ≤ R)
    (hp : ∀ i < (16 * n), value bf16 (a i) ≠ 0 → value bf16 (b i) ≠ 0 → place bf16 (value bf16 (a i)) * place bf16 (value bf16 (b i)) ≤ S + R) :
    (f32.ex false w).fin = true ∧ (c < 2 ^ 32 → w < 2 ^ 32) ∧ |value f32 w| ≤ |value f32 c| + ∑ i ∈ range (16 * n), |value bf16 (a i) * value bf16 (b i)| ∧
      |value f32 w - (value f32 c + ∑ i ∈ range (16 * n), value bf16 (a i) * value bf16 (b i))| ≤ 10 * n / 2 ^ 24 * S + (16 * n) / 2 ^ 25 * R := by
  obtain ⟨r, rfl, rfl, hr⟩ := h
  let P := fun i => value bf16 (a i) * value bf16 (b i)
  have key : ∀ j ≤ n, (f32.ex false (r j)).fin = true ∧ (r 0 < 2 ^ 32 → r j < 2 ^ 32) ∧ |value f32 (r j)| ≤ 2 ^ 125 + j * 2 ^ 36 ∧ |value f32 (r j)| ≤ |value f32 (r 0)| + ∑ i ∈ range (16 * j), |P i| ∧
      |value f32 (r j) - (value f32 (r 0) + ∑ i ∈ range (16 * j), P i)| ≤ 10 * j / 2 ^ 24 * S + 16 * j / 2 ^ 25 * R := by
    intro j
    induction j with
    | zero => intro _; exact ⟨hc.1, id, by simpa using hc.2, by simp, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨hf, hl, hn', hm, he⟩ := ih (by omega)
      have hj' : (j : ℝ) ≤ 12 := by exact_mod_cast (by omega : j ≤ 12)
      have hsub : (∑ i ∈ range (16 * (j + 1)), |P i|) ≤ ∑ i ∈ range (16 * n), |P i| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => abs_nonneg _
      rw [split_sum] at hsub
      obtain ⟨d, hd, hf', hd', hm', he'⟩ := dot_error (f := bf16) (a := ⟨_, operand_length (elem := fun i => a (16 * j + i))⟩) (b := ⟨_, operand_length (elem := fun i => b (16 * j + i))⟩) (c := r j)
        (by decide) (in_chunk fun i hi => ha i (by omega)) (in_chunk fun i hi => hb i (by omega)) ⟨hf, hn'.trans (by linarith)⟩
      obtain rfl := hr j (by omega) d hd
      simp only [List.zip_map', List.map_map, Function.comp_def, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at hd' hm' he'
      change (∑ i ∈ range 16, |P (16 * j + i)|) ≤ _ at hd'
      change |value f32 (r (j + 1))| ≤ |value f32 (r j)| + ∑ i ∈ range 16, |P (16 * j + i)| at hm'
      have hw : |value f32 (r j)| + ∑ i ∈ range 16, |P (16 * j + i)| ≤ S := by linarith
      have hδ : |value f32 (r (j + 1)) - (value f32 (r j) + ∑ i ∈ range 16, P (16 * j + i))| ≤ 16 * (S + R) / 2 ^ 25 + S / 2 ^ 23 := by
        refine he' S (S + R) hw (by linarith) fun p hp' => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp'
        exact fun h1 h2 => ⟨hS, hp _ (by have := List.mem_range.mp hi; omega) h1 h2⟩
      rw [split_sum, split_sum]
      refine ⟨hf', fun h => FA4Causal.Near.dot_lt (hl h) hd, ?_, by linarith, ?_⟩
      · push_cast; linarith
      · refine (abs_sub_le _ (value f32 (r j) + ∑ i ∈ range 16, P (16 * j + i)) _).trans ?_
        rw [← add_assoc (value f32 (r 0)), add_sub_add_right_eq_sub]
        push_cast; linarith
  obtain ⟨h1, h2, -, h3, h4⟩ := key n le_rfl
  exact ⟨h1, h2, h3, h4⟩

/-- Nonnegative weights times signed values: `M` bounds the values where the weight is not zero. -/
theorem Products.pv {p v : Nat → Nat} {c w : Nat} {M : ℝ} (h : Products 4 p v c w) (hM : 1 / 2 ^ 104 ≤ M)
    (ha : ∀ i < 64, Operand bf16 (p i)) (hb : ∀ i < 64, Operand bf16 (v i)) (hc : (f32.ex false c).fin = true ∧ |value f32 c| ≤ 2 ^ 125)
    (hp : ∀ i < 64, 0 ≤ value bf16 (p i)) (hv : ∀ i < 64, value bf16 (p i) ≠ 0 → |value bf16 (v i)| ≤ M) :
    let X := ∑ i ∈ range 64, value bf16 (p i) * |value bf16 (v i)|
    (f32.ex false w).fin = true ∧ |value f32 w| ≤ |value f32 c| + X ∧
      |value f32 w - (value f32 c + ∑ i ∈ range 64, value bf16 (p i) * value bf16 (v i))| ≤ 40 / 2 ^ 24 * (|value f32 c| + X) + 4 / 2 ^ 25 * M := by
  intro X
  have hX : ∑ i ∈ range 64, |value bf16 (p i) * value bf16 (v i)| = X := Finset.sum_congr rfl fun i hi => by rw [abs_mul, abs_of_nonneg (hp i (Finset.mem_range.mp hi))]
  have hx : 0 ≤ X := by rw [← hX]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hz : (0 : ℝ) < 2 ^ (-126 : ℤ) := by positivity
  obtain ⟨h1, -, h2, h3⟩ := Products.error (S := |value f32 c| + X + 2 ^ (-126 : ℤ)) (R := M / 32) h (by decide) (by linarith [abs_nonneg (value f32 c)]) ha hb hc (by rw [hX]; linarith) (by linarith [show (0 : ℝ) ≤ 1 / 2 ^ 104 by positivity])
    fun i hi hz' _ => by
      have h := hp i hi
      have s : value bf16 (p i) * |value bf16 (v i)| ≤ X := Finset.single_le_sum (f := fun k => value bf16 (p k) * |value bf16 (v k)|) (fun k hk => mul_nonneg (hp k (Finset.mem_range.mp hk)) (abs_nonneg _)) (Finset.mem_range.mpr hi)
      have h₁ : place bf16 (value bf16 (p i)) ≤ value bf16 (p i) + 2 ^ (-126 : ℤ) := by
        unfold place; rw [abs_of_nonneg h]; exact max_le_add_of_nonneg h hz.le
      have h₂ : place bf16 (value bf16 (v i)) ≤ |value bf16 (v i)| + 2 ^ (-126 : ℤ) := max_le_add_of_nonneg (abs_nonneg _) hz.le
      have hp' : |value bf16 (p i)| ≤ 2 ^ 16 := (ha i hi).bound
      have hv' : |value bf16 (v i)| ≤ 2 ^ 16 := (hb i hi).bound
      refine (mul_le_mul h₁ h₂ (by unfold place; positivity) (by positivity)).trans ?_
      linarith only [s, hM, abs_nonneg (value f32 c), hv', hp', le_abs_self (value bf16 (p i))]
  norm_num only [Nat.reduceMul, Nat.cast_ofNat] at h2 h3
  rw [hX] at h2
  refine ⟨h1, h2, h3.trans ?_⟩
  linarith only [hM]

end Lachesis.FA4SplitContext

#print axioms Lachesis.FA4SplitContext.Products.pv
