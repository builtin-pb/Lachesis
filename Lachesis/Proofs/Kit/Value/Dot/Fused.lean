import Model.Numerics
import Model.Approx
import Mathlib.Algebra.Order.Floor.Semifield

/-! # The size of a fused sum

Alignment to any D15 window truncates toward zero. Its magnitude is at most the sum of the magnitudes of the input terms, independently of how the window is chosen.
-/

namespace Lachesis.Numerics

open Lachesis.Float (Term)

theorem floor_shift (n : Nat) (k : ℤ) :
    (if 0 ≤ k then n * 2 ^ k.toNat else n / 2 ^ (-k).toNat) = ⌊(n : ℝ) * 2 ^ k⌋₊ := by
  split
  next h =>
    have hp : (2 : ℝ) ^ k = ((2 ^ k.toNat : Nat) : ℝ) := by
      rw [Nat.cast_pow,Nat.cast_ofNat,← zpow_natCast,Int.toNat_of_nonneg h]
    rw [hp,← Nat.cast_mul,Nat.floor_natCast]
  next h =>
    have hp : (2 : ℝ) ^ k = (((2 ^ (-k).toNat : Nat) : ℝ))⁻¹ := by
      rw [Nat.cast_pow,Nat.cast_ofNat,← zpow_natCast,Int.toNat_of_nonneg (by omega),← zpow_neg,neg_neg]
    rw [hp,← div_eq_mul_inv,Nat.floor_div_natCast,Nat.floor_natCast]

theorem term_shift (n : ℤ) (k : ℤ) :
    ((n * 2 ^ k.toNat).tdiv (2 ^ (-k).toNat)).natAbs =
      ⌊(n.natAbs : ℝ) * 2 ^ k⌋₊ := by
  rw [← floor_shift,Int.natAbs_tdiv,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
  change n.natAbs * 2 ^ k.toNat / 2 ^ (-k).toNat = _
  split
  next h => simp [show (-k).toNat = 0 by omega]
  next h => simp [show k.toNat = 0 by omega]

private theorem trunc_sum (q : ℤ) (ts : List Term) (s : ℤ) :
    ((ts.foldl (fun s t =>
      let k := t.exp - t.frac - q
      s + (t.sig * 2 ^ k.toNat).tdiv (2 ^ (-k).toNat)) s).natAbs : ℝ) * 2 ^ q ≤
      (s.natAbs : ℝ) * 2 ^ q + (ts.map fun t => (t.sig.natAbs : ℝ) * 2 ^ (t.exp - t.frac : ℤ)).sum := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    refine (ih _).trans ?_
    rw [← add_assoc]
    refine add_le_add_left ?_ _
    let k := t.exp - t.frac - q
    let y := (t.sig * 2 ^ k.toNat).tdiv (2 ^ (-k).toNat)
    have h : ((s+y).natAbs : ℝ) ≤ (s.natAbs : ℝ) + y.natAbs := by exact_mod_cast Int.natAbs_add_le s y
    refine (mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ q)).trans ?_
    rw [add_mul]
    refine add_le_add_right ?_ _
    unfold y
    rw [term_shift]
    refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans_eq ?_
    rw [mul_assoc,← zpow_add₀ two_ne_zero,show k+q = t.exp - t.frac by unfold k; omega]

theorem fused_abs (F : Nat) (floor : ℤ) (ts : List Term) :
    let (s,q) := fused F floor ts
    (s.natAbs : ℝ) * 2 ^ q ≤ (ts.map fun t => (t.sig.natAbs : ℝ) * 2 ^ (t.exp - t.frac : ℤ)).sum := by
  simp only [fused]
  exact (trunc_sum _ _ 0).trans_eq (by simp)

end Lachesis.Numerics
