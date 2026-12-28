import Kernels.SpeculativeTree.ScanGroups
import Kernels.SpeculativeTree.ScanDelta
import Kernels.SpeculativeTree.CoarseSum

/-! # A lane's running sum of four

On later cuts a completed lane still contributes its full rounding
error. On earlier cuts its contribution is zero. -/

namespace Lachesis.SpeculativeTree.Scan
noncomputable section
open Finset Lachesis.Float

def localDelta (f : Nat → Nat) (n i : Nat) : ℝ :=
  value (sequential f (min i n)) - ∑ j ∈ range (min i n), value (f j)

private theorem more (f : Nat → Nat) (n i : Nat) :
    localDelta f (n+1) i = localDelta f n i +
      if n < i then roundError (sequential f n) (f n) else 0 := by
  unfold localDelta
  by_cases h : n < i
  · rw [ite_eq_left h, min_eq_right h, min_eq_right h.le, sequential_succ,
      sum_range_succ, roundError]
    ring
  rw [ite_eq_right h, min_eq_left (by omega : i ≤ n+1), min_eq_left (by omega : i ≤ n), add_zero]

local notation "ε" => (1.000002 / 2^24 : ℝ)

theorem lane_cost {zs : List Nat} {φ f : Nat → Nat} {n : Nat}
    (ord : zs.Pairwise (· < ·)) (mono : Monotone φ)
    (hf : ∀ j < n, f j < 0x7f800000) (hn : n ≤ 4)
    (hs : (∑ j ∈ range n, value (f j)) ≤ 3/2) :
    variation 0 (zs.map fun z => localDelta f n (φ z)) ≤
      ((n-1 : Nat):ℝ) * ε * ∑ j ∈ range n, value (f j) := by
  induction n with
  | zero =>
    have hz (i) : localDelta f 0 i = 0 := by
      simp [localDelta, sequential, show value 0 = 0 from f32_zero]
    simp only [hz, variation.zero]
    simp
  | succ n ih =>
    let m := ∑ j ∈ range n, value (f j)
    have hw := hf n (by omega)
    have hm : m ≤ m + value (f n) := le_add_of_nonneg_right (unsigned_fin hw).2
    rw [sum_range_succ] at hs ⊢
    have small : m ≤ 3/2 := hm.trans hs
    have prev := ih (fun j hj => hf j (by omega)) (by omega) small
    have term : variation 0 (zs.map fun z =>
        if n < φ z then roundError (sequential f n) (f n) else 0) ≤
        |roundError (sequential f n) (f n)| := by
      apply variation.interval _ _ _ ord
      exact fun _ _ _ hij _ hi _ => hi.trans_le (mono hij.le)
    simp only [more]
    apply (vadd prev term).trans
    have approx := sequential_approx (f := f) (d := 0) (n := n) (g := fun j => value (f j))
      (fun j hj => Approx.exact (hf j (by omega))) small (by omega)
    cases n with
    | zero =>
      have hz : value 0 = 0 := f32_zero
      simp [roundError,show sequential f 0 = 0 from rfl,zero_add_value hw,hz]
    | succ n =>
      have er := approx.local_error (Approx.exact hw) hs (by omega)
      have mul := mul_le_mul_of_nonneg_left hm (show 0 ≤ (n:ℝ)*ε by positivity)
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,roundError]
      dsimp [m] at mul
      linarith only [er,mul]

end
end Lachesis.SpeculativeTree.Scan
