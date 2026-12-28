import Kernels.FA4Backward.Accounting

/-!
# From the gradient's pairs to the producers' partials

A Q word sees a whole number of key pairs, rounded up for the last row
of its query tile. K and V see two groups of four query heads interleaved
within each visited row. The two reindexings apply to the exact product
and both of its error estimates, since each vanishes on masked pairs.
-/

namespace Lachesis.Backward.Partition
open Finset (range)

variable {c : Call} {y : Cell}

theorem total_range (g : Nat → ℝ) :
    total c y g = ∑ p ∈ range (additions c y), g p := by
  rw [total, labels, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

private theorem blocks (g : Nat → ℝ) (b m : Nat) :
    ∑ i ∈ range (b*m), g i = ∑ p ∈ range m, ∑ k ∈ range b, g (b*p+k) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]

/-- The first rows skipped by the K/V producers contribute zero. The four
consecutive terms within each visited row belong to four different heads. -/
private theorem rows (g : Nat → Nat → ℝ) {n start m : Nat}
    (hlen : n = start + m) (hz : ∀ h i, i < start → g h i = 0) :
    ∑ h ∈ range 8, ∑ i ∈ range n, g h i =
      ∑ p ∈ range 2, ∑ z ∈ range (4*m), g (4*p+z%4) (start+z/4) := by
  rw [blocks (fun h => ∑ i ∈ range n, g h i) 4 2]
  refine Finset.sum_congr rfl fun p _ => ?_
  conv =>
    rhs
    rw [blocks _ 4 m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hs : ∑ i ∈ range start, g (4*p+k) i = 0 :=
    Finset.sum_eq_zero fun i hi => hz _ i (Finset.mem_range.mp hi)
  rw [hlen, Finset.sum_range_add, hs, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (4*i+k)%4 = k by omega, show (4*i+k)/4 = i by omega]

/-- The producers cover all unmasked terms exactly once, including for a
rectangular causal mask with empty query rows or a partial last key pair. -/
theorem sum (hc : c.Sizes) (hy : y.Valid c) (g : Term → ℝ)
    (hz : ∀ t, keep c t.i t.j = false → g t = 0) :
    sumPairs c y g = total c y (fun p => terms c y p g) := by
  rw [sumPairs, total_range]
  by_cases hq : y.x = .q
  · simp only [hq, ↓reduceIte, terms, count, depth, term]
    rw [← blocks (fun j => g ⟨y.h,y.i,j⟩) 256 (additions c y)]
    refine Finset.sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
    all_goals
      intro j hj hj'
      apply hz
      simp only [keep, decide_eq_false_iff_not]
      simp only [Finset.mem_range, additions, hq, ↓reduceIte] at hj hj'
      omega
  · have hi := hy.2.2.1
    have hrow : c.rows y.x = c.keys := by
      cases hx : y.x with
      | q => exact (hq hx).elim
      | k | v => rfl
    rw [hrow] at hi
    let start := firstQuery c y.i
    let m := c.queries - start
    have hle : start ≤ c.queries := by dsimp [start, firstQuery]; omega
    have hcount : count c y = 4*m := by
      have h32 := hc.full
      simp only [count, depth, hq, ↓reduceIte, m, start, firstQuery]
      omega
    have h := rows (fun h i => g ⟨8*y.h+h,i,y.i⟩)
      (n := c.queries) (start := start) (m := m) (by dsimp [m]; omega) (by
        intro h i hi'
        apply hz
        simp only [keep, decide_eq_false_iff_not]
        dsimp [start, firstQuery] at hi'
        omega)
    simpa only [hq, ↓reduceIte, additions, terms, hcount, term, start, Nat.add_assoc] using h

variable (hc : c.Sizes) (hy : y.Valid c) (a : Front.KLaunch)
include hc hy

theorem unscaled_eq :
    unscaled c a y = total c y (fun p => terms c y p (product c a y)) := by
  apply sum hc hy (product c a y)
  intro t ht
  simp [product, factor, probability, weight, ht]

theorem weight_eq :
    sumPairs c y (weightBound c a y) = total c y (fun p => terms c y p (weightBound c a y)) := by
  apply sum hc hy
  intro t ht
  simp [weightBound, ht]

theorem error_eq :
    sumPairs c y (productError c a y) = total c y (fun p => terms c y p (productError c a y)) := by
  apply sum hc hy
  intro t ht
  simp [productError, allowance, ht]

theorem magnitude_eq :
    additions c y * f + sumPairs c y (weightBound c a y) = total c y (magnitude c a y) := by
  rw [weight_eq hc hy a, total_range, total_range]
  simp only [magnitude, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem localError_eq :
    sumPairs c y (productError c a y) + 80*u*depth c y*total c y (magnitude c a y) =
      total c y (localError c a y) := by
  rw [error_eq hc hy a, total_range, total_range, total_range]
  simp only [localError, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem bound_eq :
    bound c a y =
      |post y.x - scale y.x| * |unscaled c a y| + |post y.x| * total c y (localError c a y) +
        rounding c y * total c y (magnitude c a y) + f := by
  dsimp only [bound]
  rw [magnitude_eq hc hy a, localError_eq hc hy a]

end Lachesis.Backward.Partition

#print axioms Lachesis.Backward.Partition.unscaled_eq
#print axioms Lachesis.Backward.Partition.bound_eq
