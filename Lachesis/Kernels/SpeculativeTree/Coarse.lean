import Kernels.SpeculativeTree.Spec

/-! # The rounded coarse prefixes of an exact, padded residual -/

namespace Lachesis.SpeculativeTree

/-- Prefix `c` precedes chunk `c`. Every step is compared with the exact
mass of that chunk, including padding by zero in the final one. -/
structure Coarse (r : Nat → Nat) (v m : Nat) : Prop where
  unsigned : ∀ c ≤ m, sequential (chunkSum r) c < 0x7f800000
  upper : ∀ c ≤ m, value (sequential (chunkSum r) c) ≤ 2
  mono : ∀ i j, i ≤ j → j ≤ m →
    value (sequential (chunkSum r) i) ≤ value (sequential (chunkSum r) j)
  total : |value (sequential (chunkSum r) m) - ∑ z ∈ Finset.range v, value (r z)| ≤
    ((m : ℝ)+39)/2^24 * (∑ z ∈ Finset.range v, value (r z))
  step : ∀ c < m,
    let s := ∑ i ∈ Finset.Ico (4096*c) (4096*(c+1)), value (r i)
    |value (sequential (chunkSum r) (c+1)) - value (sequential (chunkSum r) c) - s| ≤
      value (sequential (chunkSum r) m)/2^24 + 41/2^24*s
  empty : ∀ c < m, (∑ i ∈ Finset.Ico (4096*c) (4096*(c+1)), value (r i)) = 0 →
    value (sequential (chunkSum r) (c+1)) = value (sequential (chunkSum r) c)

theorem Coarse.ratio {r : Nat → Nat} {v m : Nat} (h : Coarse r v m) (hm : m ≤ 512)
    (hr : 0 < ∑ z ∈ Finset.range v, value (r z)) :
    0 < value (sequential (chunkSum r) m) ∧
      (∑ z ∈ Finset.range v, value (r z)) / value (sequential (chunkSum r) m) ≤ 1.00004 := by
  have hc : ((m:ℝ)+39)/2^24 ≤ 551/2^24 := by
    have cast : (m:ℝ) ≤ 512 := by exact_mod_cast hm
    linarith only [cast]
  have lo := (abs_le.mp (h.total.trans (mul_le_mul_of_nonneg_right hc hr.le))).1
  have pos : 0 < value (sequential (chunkSum r) m) := by linarith only [hr,lo]
  exact ⟨pos, (div_le_iff₀ pos).mpr (by linarith only [hr,lo])⟩

end Lachesis.SpeculativeTree
