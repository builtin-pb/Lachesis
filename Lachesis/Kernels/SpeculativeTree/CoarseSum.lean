import Kernels.SpeculativeTree.CoarseApprox
import Kernels.SpeculativeTree.FPAdd
import Mathlib.Algebra.BigOperators.Intervals

/-! # Path lengths of the two kinds of partial sums -/

namespace Lachesis.SpeculativeTree
open Finset Lachesis.Float

theorem sequential_succ (f : Nat → Nat) (n : Nat) :
    sequential f (n+1) = fp .add (sequential f n) (f n) := by
  simp [sequential,List.range_succ]

variable {f : Nat → Nat} {g : Nat → ℝ} {d h i n : Nat}

theorem balanced_approx (hf : ∀ j ∈ Ico i (i+2^h), Approx (f j) (g j) d)
    (hs : (∑ j ∈ Ico i (i+2^h), g j) ≤ 3/2) (hd : d+h ≤ 550) :
    Approx (balanced f h i) (∑ j ∈ Ico i (i+2^h), g j) (d+h) := by
  induction h generalizing i with
  | zero =>
    simp only [pow_zero,Nat.Ico_succ_singleton,sum_singleton,balanced,Nat.add_zero]
    exact hf i (by simp)
  | succ h ih =>
    have split : i + 2^(h+1) = i + 2^h + 2^h := by rw [pow_succ]; omega
    rw [split] at hf hs ⊢
    have l : ∀ j ∈ Ico i (i+2^h), Approx (f j) (g j) d := by
      intro j hj
      apply hf
      rw [mem_Ico] at hj ⊢
      omega
    have r : ∀ j ∈ Ico (i+2^h) (i+2^h+2^h), Approx (f j) (g j) d := by
      intro j hj
      apply hf
      rw [mem_Ico] at hj ⊢
      omega
    rw [← sum_Ico_consecutive g (Nat.le_add_right i (2^h)) (Nat.le_add_right _ (2^h))] at hs ⊢
    have la := ih l (le_trans (le_add_of_nonneg_right (sum_nonneg fun j hj => (r j hj).nonneg)) hs)
      (by omega)
    have ra := ih r (le_trans (le_add_of_nonneg_left (sum_nonneg fun j hj => (l j hj).nonneg)) hs)
      (by omega)
    exact la.add ra hs (by omega)

/-- The initial addition to zero is exact and costs no rounding. -/
theorem sequential_approx (hf : ∀ j < n, Approx (f j) (g j) d)
    (hs : (∑ j ∈ range n, g j) ≤ 3/2) (hd : d+(n-1) ≤ 550) :
    Approx (sequential f n) (∑ j ∈ range n, g j) (d+(n-1)) := by
  induction n with
  | zero =>
    simp only [sum_range_zero]
    have ez : value 0 = 0 := f32_zero
    rw [← ez]
    exact Approx.exact (by change 0 < 0x7f800000; decide)
  | succ n ih =>
    rw [sum_range_succ] at hs ⊢
    have last := hf n (Nat.lt_succ_self _)
    cases n with
    | zero =>
      have zero : fp .add 0 (f 0) = f 0 :=
        add_exact (by decide) last.word last.word (by rw [show value 0 = 0 from f32_zero,zero_add])
      rw [sequential_succ,show sequential f 0 = 0 from rfl,zero,sum_range_zero,zero_add]
      exact last
    | succ n =>
      have before := ih (fun j hj => hf _ (Nat.lt_succ_of_lt hj))
        (le_trans (le_add_of_nonneg_right last.nonneg) hs) (by omega)
      rw [sequential_succ]
      exact before.add (last.mono (by omega)) hs (by omega)

end Lachesis.SpeculativeTree
#print axioms Lachesis.SpeculativeTree.balanced_approx
#print axioms Lachesis.SpeculativeTree.sequential_approx
