import Kernels.SparseAttention.Weights

/-! # From tiles to the selected positions

Flatten each tile in order, keeping repeated slot numbers as distinct
positions. The zero weights remove both masked and padding entries. -/

namespace Lachesis.SparseAttention
open Front
open Lachesis.Float (bf16)
open Finset (range)

private theorem flatten (F : Nat → ℝ) (n : Nat) :
    running (fun t j => F (64*t+j)) n = ∑ i ∈ range (64*n), F i := by
  unfold running
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ _ n, ih, Nat.mul_succ, Finset.sum_range_add]

private theorem kept_sum (k : KLaunch) (r : Nat) (F : Nat → ℝ) :
    running (fun t j => if selected k r (64*t+j) then F (64*t+j) else 0) (tiles k r) =
      ∑ i ∈ kept k r, F i := by
  have h : (range (64 * tiles k r)).filter (fun i => selected k r i) = kept k r := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, kept_iff]
    exact ⟨And.right, fun hs => ⟨by have := mem_tiles (kept_iff.mpr hs); omega, hs⟩⟩
  rw [← h, Finset.sum_filter]
  exact flatten (fun i => if selected k r i then F i else 0) _

theorem running_mass (k : KLaunch) (d : KDecoded) (r h : Nat) (a : ℝ) :
    running (keyWeight k d r h a) (tiles k r) = mass k d r a h :=
  kept_sum k r (weight k d r a h)

theorem running_pos {k : KLaunch} {d : KDecoded} {r h : Nat} {a : ℝ}
    (hne : kept k r ≠ ∅) : 0 < running (keyWeight k d r h a) (tiles k r) := by
  rw [running_mass]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) (Finset.ne_empty_iff_nonempty.mp hne)

theorem running_mean (k : KLaunch) (d : KDecoded) (r h e : Nat) (a : ℝ) (f : ℝ → ℝ) :
    running (fun t j => keyWeight k d r h a t j * f (value bf16 (operand k d true r t j e)))
      (tiles k r) = mean k d r a h e f * mass k d r a h := by
  have hs : running (fun t j => keyWeight k d r h a t j *
      f (value bf16 (operand k d true r t j e))) (tiles k r) =
      ∑ i ∈ kept k r, weight k d r a h i * f (value bf16 (cache k d (slot k r i) e)) := by
    rw [← kept_sum]
    unfold running
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
    cases hsel : selected k r (64*t+j) <;> simp [keyWeight, operand, hsel]
  rw [hs, mean]
  by_cases he : kept k r = ∅
  · simp [he]
  have hp : 0 < mass k d r a h := by rw [← running_mass]; exact running_pos he
  rw [div_mul_cancel₀ _ hp.ne']

theorem Ordinary.logical_values {k : KLaunch} {d : KDecoded} {r g e : Nat} {m : ℝ}
    (a : Ordinary k d r g) (he : e < 512) (hm : 1/2^100 ≤ m)
    (hv : ∀ i ∈ kept k r, |value bf16 (cache k d (slot k r i) e)| ≤ m) :
    ∀ t < tiles k r, ∀ j < 64, finiteSmall (operand k d true r t j e) ∧
      |value bf16 (operand k d true r t j e)| ≤ m := by
  intro t ht j hj
  cases hs : selected k r (64*t+j) with
  | true =>
    simp only [operand, hs, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      Bool.true_or]
    exact ⟨a.2.2.2.2 _ (by omega) e (by omega), hv _ (kept_iff.mpr hs)⟩
  | false =>
    have hz : value bf16 0 = 0 := by
      norm_num [value, Float.Ex.toRat, show bf16.ex false 0 = .num false 0 1 (-133) from rfl]
    have hf : (bf16.ex false 0).fin = true := rfl
    have h₀ : 0 ≤ m := by linarith only [hm]
    simp [operand, hs, finiteSmall, hz, hf, h₀]

end Lachesis.SparseAttention
