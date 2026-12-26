import Kernels.MegaMoeEightGpus.Record

/-! # The named barriers: their lines, their warps, and how often a thread has passed them -/

namespace Lachesis.MegaMoeEightGpus
open Flow

/-- The lines at each barrier. -/
def wgLs : List Nat := [3903, 4027, 4452, 4574, 5004, 5126, 5323, 5463, 5505, 5645, 5691]
def barLs : Nat → List Nat
  | 0 => [319, 440, 851, 1044, 1054, 1076, 1086]
  | 1 => [530, 784, 3278, 5803]
  | 2 => [5160, 5765, 5777, 5787]
  | 9 => [1286, 2392, 3247, 5774, 6485]
  | 3 | 4 => wgLs
  | _ => []
/-- Its threads, counted. -/
def barN : Nat → Nat
  | 1 | 9 => 384
  | 2 => 256
  | _ => 128
/-- Its warps, and each's place. -/
def barW : Nat → List Nat
  | 0 => [0, 1, 2, 3]
  | 1 => [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15]
  | 2 => [8, 9, 10, 11, 12, 13, 14, 15]
  | 9 => [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
  | 3 => [8, 9, 10, 11]
  | 4 => [12, 13, 14, 15]
  | _ => []
/-- The barrier of a line, for a warp. -/
def barOf (p w : Nat) : Nat := bif wgLs.any (Nat.beq p) then 3 + (w - 8) / 4 else ([0, 1, 2, 9].find? fun b => (barLs b).any (Nat.beq p)).getD 0

/-- How often a thread has passed the lines `L`. -/
def cntL (L : List Nat) (st : Nat → State) : Nat → Nat
  | 0 => 0
  | i + 1 => cntL L st i + if (st i).pc ∈ L then 1 else 0
theorem cntL_mono {L : List Nat} {st : Nat → State} {i j : Nat} (h : i ≤ j) : cntL L st i ≤ cntL L st j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right ..)
theorem cntL_inj {L : List Nat} {st : Nat → State} {i j : Nat} (hi : (st i).pc ∈ L) (hj : (st j).pc ∈ L) (h : cntL L st i = cntL L st j) : i = j := by
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · have := cntL_mono (L := L) (st := st) (show i + 1 ≤ j from h1); simp only [cntL, hi, ite_true] at this; omega
  · exact h1
  · have := cntL_mono (L := L) (st := st) (show j + 1 ≤ i from h1); simp only [cntL, hj, ite_true] at this; omega
theorem cntL_last {L : List Nat} {st : Nat → State} : ∀ {i n : Nat}, cntL L st i = n + 1 → ∃ j < i, (st j).pc ∈ L ∧ cntL L st j = n
  | 0, _, h => by cases h
  | i + 1, n, h => by
    by_cases hi : (st i).pc ∈ L
    · simp only [cntL, hi, ite_true] at h; exact ⟨i, Nat.lt_succ_self i, hi, by omega⟩
    · simp only [cntL, hi, ite_false, Nat.add_zero] at h
      obtain ⟨j, h1, h2⟩ := cntL_last h; exact ⟨j, by omega, h2⟩

end Lachesis.MegaMoeEightGpus
