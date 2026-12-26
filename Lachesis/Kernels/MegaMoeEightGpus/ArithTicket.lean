import Kernels.MegaMoeEightGpus.ArithPlace

/-!
# Tickets

The products are shared out by tickets from counters in pairs, a counter for each half of the 74 pairs of blocks: a ticket `x` of side `g` is the product of block `x / w` of rows with slice `w * g + x % w` of the matrix, where `w` slices of 256 lines are a half of the matrix: 12 of the first, 14 of the second. The words 28 and 32 are the experts' first products, 36 and 40 their second, 44 and 48 the shared expert's first, 52 and 56 its second. -/

namespace Lachesis.MegaMoeEightGpus.Arith
open Finset

/-- **What ticket `x` of side `g` stands for**: a block of rows, a slice of the matrix. -/
def task (w g x : Nat) : Nat × Nat := (x / w, w * g + x % w)

/-! ## The text's numbers -/

theorem twelve {x : Nat} (h : x < 2 ^ 32) : x * 2863311531 / 2 ^ 32 / 2 ^ 3 = x / 12 := by omega
theorem fourteen {x : Nat} (h : x < 2 ^ 32) : x / 2 * 2454267027 / 2 ^ 32 / 2 ^ 2 = x / 14 := by omega
/-- **The side** of block `c`'s pair, and the byte that it adds to a counter's address; the other side's (1111–1127, 2843–2846). -/
theorem side : ∀ c < 148, c / 2 ^ 1 &&& 1 = c / 2 % 2 ∧ (2 * c &&& 4) = 4 * (c / 2 % 2) ∧ (4 * (c / 2 % 2)) ^^^ 4 = 4 * (1 - c / 2 % 2) ∧ (c / 2 % 2) ^^^ 1 = 1 - c / 2 % 2 ∧ (2 ^ 32 - 1 - c / 2 ^ 1) &&& 1 = 1 - c / 2 % 2 := by decide +kernel

/-! ## Each ticket another product -/

variable {w B : Nat}

/-- **No two tickets are for one product.** -/
theorem task_inj {g g' x x' : Nat} (hw : 0 < w) (h : task w g x = task w g' x') : g = g' ∧ x = x' := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have e1 := Nat.mod_lt x hw; have e2 := Nat.mod_lt x' hw
  have h3 : g = g' := by rw [← Nat.div_eq_of_lt_le (k := g) (m := w * g + x % w) (n := w) (by rw [Nat.mul_comm]; omega) (by rw [Nat.add_mul, Nat.mul_comm]; omega), h2]; exact Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.add_mul, Nat.mul_comm]; omega)
  subst h3
  exact ⟨rfl, by rw [← Nat.div_add_mod x w, ← Nat.div_add_mod x' w, h1, show x % w = x' % w by omega]⟩

/-- **A ticket's lines of the matrix** (256 a slice): below 6,144 of the first, 7,168 of the second. -/
theorem lines {s : Nat} : (s < 24 → 256 * s + 256 ≤ 6144) ∧ (s < 28 → 256 * s + 256 ≤ 7168) := by omega

/-! ## Which branches there are -/

/-- The contract's numbers of rows. -/
def Rows (n : Nat) : Prop := (938 ≤ n ∧ n ≤ 1429) ∨ (1924 ≤ n ∧ n ≤ 2048)

/-- **The shared expert's blocks.** -/
theorem shared_blk {n : Nat} (h : Rows n) : (n ≤ 960 ∧ blk n = 5) ∨ (961 ≤ n ∧ n ≤ 1152 ∧ blk n = 6) ∨ (1153 ≤ n ∧ n ≤ 1344 ∧ blk n = 7) ∨ (1345 ≤ n ∧ n ≤ 1429 ∧ blk n = 8) ∨ (1924 ≤ n ∧ blk n = 11) := by
  unfold Rows at h; unfold blk; omega
/-- **The shared expert's second products always come last**: 2627 always leaves for 2715, so 2628–2714 are never run; 3121 never leaves, so 3122–3214 are. -/
theorem shared_last {n : Nat} (h : Rows n) : (n + 4294966911) % 2 ^ 32 < 4294966720 ∧ ¬4294966719 < (n + 4294966911) % 2 ^ 32 := by unfold Rows at h; omega
/-- **At the other side's counter** a scheduler asks as well when its own has run out, but only where the two have 148 tickets or more, two for each pair of blocks: the shared expert's first products from 7 blocks on (1160), its second from 6 on (3159). -/
theorem shared_steal {n : Nat} (h : Rows n) : ((n + 191) % 2 ^ 32 < 1344 ↔ 2 * (12 * blk n) < 148) ∧ ((n + 191) % 2 ^ 32 < 1344 ↔ n ≤ 1152) ∧ ((n + 191) % 2 ^ 32 < 1152 ↔ 2 * (14 * blk n) < 148) ∧ ((n + 191) % 2 ^ 32 < 1152 ↔ n ≤ 960) := by
  unfold Rows at h; unfold blk; omega
end Lachesis.MegaMoeEightGpus.Arith
