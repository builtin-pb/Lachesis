import Kernels.FA4SplitContext.CombineBallot
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.BooleanAlgebra

/-! # The exact partition used by both floating butterflies -/

namespace Lachesis.FA4SplitContext.Combine
open Finset
variable {i k : Nat}

def bucket (k i : Nat) := (range 32).filter (fun j => j % k = i % k)

theorem bucket32 (hi : i < 32) : bucket 32 i = {i} := by
  ext j
  simp only [bucket,mem_filter,mem_range,mem_singleton]
  constructor
  · rintro ⟨hj,h⟩
    rwa [Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hi] at h
  rintro rfl
  exact ⟨hi,rfl⟩

theorem bucket1 (i : Nat) : bucket 1 i = range 32 := by
  ext j
  simp [bucket,Nat.mod_one]

theorem partner_bound (i k : Nat) : other k i < 32 := Nat.mod_lt _ (by decide)

private theorem residue : ∀ i < 32, ∀ k ∈ [16,8,4,2,1],
    other k i % (2*k) = if i % (2*k) < k then i % (2*k) + k else i % (2*k) - k := by
  decide +kernel

theorem branches (hi : i < 32) (hk : k ∈ [16,8,4,2,1]) :
    bucket k i = bucket (2*k) i ∪ bucket (2*k) (other k i) ∧
    Disjoint (bucket (2*k) i) (bucket (2*k) (other k i)) := by
  have res := residue i hi k hk
  have halves (j : Nat) :
      (j % k = i % k ↔ j % (2*k) = i % (2*k) ∨ j % (2*k) = other k i % (2*k)) ∧
      i % (2*k) ≠ other k i % (2*k) := by
    rw [res]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> split <;> omega
  constructor
  · ext j
    simp [bucket,(halves j).1,and_or_left]
  rw [disjoint_left]
  intro j a b
  exact (halves j).2 ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)

end Lachesis.FA4SplitContext.Combine
