import Proofs.Snapshot.Sampling.Weigh

/-! # A row, and the sums of its intervals -/
namespace Lachesis.Samp
open Targets.FiTopkToppSampling

/-- A row's probabilities, 0 past the vocabulary: there the kernel loads nothing and takes zeros. -/
def row (P : Nat → Nat) (n j : Nat) : Nat := if j < n then P j else 0

/-- `v` is a float sum of the probabilities above `x` of tokens `a` up to `b`. -/
abbrev Part (P : Nat → Nat) (x a b v : Nat) : Prop := Weigh P x (Finset.Ico a b) v

/-- `v` is the running sum of those before token `e`, one addition more than a `Part`. -/
abbrev Run (P : Nat → Nat) (x e v : Nat) : Prop := WeighBy P x 1 (Finset.Ico 0 e) v

variable {P : Nat → Nat} {x n a b c v w z : Nat}

theorem row_lt (hP : ∀ j < n, P j < 2 ^ 32) (j : Nat) : row P n j < 2 ^ 32 := by
  unfold row; split <;> [exact hP j ‹_›; decide]

theorem Part.none : Part P x a a 0 := by simpa [Part] using Weigh.empty

/-- Two adjacent intervals that meet between two chunks, two threads or two warps of one, or two tokens of a thread. -/
theorem split_at (h : 4096 ∣ b ∨ c ≤ 4 * (a / 4) + 4 ∨ 128 ∣ b ∧ c ≤ 4096 * (a / 4096) + 4096 ∨ 4 ∣ b ∧ c ≤ 128 * (a / 128) + 128) :
    Split (Finset.Ico a b) (Finset.Ico b c) := by
  rcases h with h | h | h | h
  · exact .inr (.inr (apart fun j hj j' hj' => by simp only [Finset.mem_Ico] at hj hj'; unfold slot; omega))
  · exact .inr (.inr (apart fun j hj j' hj' => by simp only [Finset.mem_Ico] at hj hj'; unfold slot; omega))
  · exact .inr (.inl (apart fun j hj j' hj' => by simp only [Finset.mem_Ico] at hj hj'; unfold warp; omega))
  · exact .inl (apart fun j hj j' hj' => by simp only [Finset.mem_Ico] at hj hj'; unfold lane; omega)

end Lachesis.Samp
