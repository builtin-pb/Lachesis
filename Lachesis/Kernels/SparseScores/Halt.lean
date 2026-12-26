import Kernels.SparseScores.Whole
import Kernels.SparseScores.Asc

/-! # Where a thread may wait for ever, and in what order threads come there -/

namespace Lachesis.SparseScores.Pf
open Front Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded}

/-! ## A time for each entry -/

/-- Which warps come first in a step: those that copy, the one that turns the scales, the one that multiplies, those that score. -/
def rank (w : Nat) : Nat := if w < 12 then 3 else if w < 14 then 0 else if w = 14 then 1 else 2
theorem rank_le (w : Nat) : rank w ≤ 3 := by unfold rank; split <;> (try split) <;> (try split) <;> omega

/-- When a thread of warp `w` in block `c` comes to an entry. -/
def tau (k : KLaunch) (c w : Nat) (y : Entry) : Nat :=
  if y.ph = 0 then y.n else if y.ph = 1 then 100 + 1000 * (y.n / 128) + 100 * rank w + y.n % 128 else 1000 * (2 * its k c + pre k c (its k c) + 10) + y.n

/-- How far an entry's number goes. -/
theorem num_le {c w l : Nat} {e : Prop} [Decidable e] {y : Entry} (hy : y ∈ prog k c w e l) : y.ph = 0 ∧ y.n < 60 ∨ y.ph = 1 ∧ y.n < 128 * (2 * its k c + pre k c (its k c)) ∨ y.ph = 2 ∧ y.n ≤ 1 := by
  unfold prog at hy
  rcases List.mem_append.1 hy with hy | hy
  · rcases List.mem_append.1 hy with hy | hy
    · have h1 := (bS _ _ y hy).1
      have h2 := ((spanStart w 1000 e).2 y hy).2
      unfold Entry.key at h2; rw [h1] at h2
      exact .inl ⟨h1, by omega⟩
    · obtain ⟨i, -, hi, hy⟩ := mem_steps.1 hy
      right; left
      have hm := pre_mono k (c := c) (show i + 1 ≤ its k c by omega)
      have h1 := (spanJob k c w 0 e l i).2 y hy
      have h2 := (spanJob k c w (128 * hd k c (i + 1) + 1) e l i).2 y hy
      unfold Entry.key at h1 h2
      have hh : hd k c (i + 1) ≤ 2 * its k c + pre k c (its k c) := by unfold hd; omega
      have hn : y.n < 128 * hd k c (i + 1) := by omega
      refine ⟨?_, by omega⟩
      generalize 128 * hd k c (i + 1) = K at *
      rcases Nat.lt_trichotomy y.ph 1 with h | h | h
      · obtain h : y.ph = 0 := by omega
        rw [h] at h2; omega
      · exact h
      · have := Nat.mul_le_mul_right (K + 1) h
        simp only [Nat.succ_mul] at this; omega
  · split at hy
    · refine .inr (.inr ⟨(bF _ _ y hy).1, ?_⟩)
      unfold fin0 at hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Nat.zero_le _
      · split at hy
        · rw [List.mem_singleton.1 hy]
        · cases hy
    · cases hy

/-- **Times go up along a thread.** -/
theorem tau_lt {c w l l' : Nat} {e e' : Prop} [Decidable e] [Decidable e'] {y y' : Entry} (hy : y ∈ prog k c w e l) (hy' : y' ∈ prog k c w e' l') (h : y.at_ k c < y'.at_ k c) : tau k c w y < tau k c w y' := by
  have h1 := num_le hy; have h2 := num_le hy'
  have hp : 128 * (2 * its k c + pre k c (its k c)) + 1280 ≤ past k c := by unfold past; omega
  have hr := rank_le w
  unfold Entry.at_ Entry.key at h
  unfold tau
  rcases h1 with ⟨p1, n1⟩ | ⟨p1, n1⟩ | ⟨p1, n1⟩ <;> rcases h2 with ⟨p2, n2⟩ | ⟨p2, n2⟩ | ⟨p2, n2⟩ <;> rw [p1, p2] at h <;> simp only [p1, p2, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] <;> omega
end Lachesis.SparseScores.Pf
