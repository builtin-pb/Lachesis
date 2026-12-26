import Kernels.TopK.X6

/-! # The three exact rounds -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- What thread `q` of block 0 keeps in a rescan. -/
def ck (F L q : Nat) : Ck := ⟨F, L, m4 L, m4 L + q, (m4 L + (2 ^ 32 - 1 - 4 * q)) % 2 ^ 32, (m4 L + (2 ^ 32 - 1 - 4 * q)) % 2 ^ 32 / 4096⟩
theorem ck_ok {F L q : Nat} (hL : L ≤ 16384) (hq : q < 1024) : (ck F L q).mm = m4 L ∧ (4 * q < m4 L → (ck F L q).e = m4 L - 4 * q - 1) ∧ (ck F L q).f = (ck F L q).e / 4096 := by
  refine ⟨rfl, fun hc => ?_, rfl⟩
  simp only [ck]; omega

theorem dig3 {K : Nat} (hK : K < 2 ^ 32) : ha1 K = 4 * (K / 2 ^ 21) ∧ ha2 K = 4 * (K / 2 ^ 10 % 2048) ∧ ha3 K = 4 * (K % 1024) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ha1, a_and, a_shr, Nat.mod_eq_of_lt hK, show Nat.min (19 % 2 ^ 32) 32 = 19 from rfl, Nat.shiftRight_eq_div_pow, show 8188 = (2 ^ 11 - 1) * 2 ^ 2 from rfl, and_mid]; omega
  · rw [ha2, a_and, a_shr, Nat.mod_eq_of_lt hK, show Nat.min (8 % 2 ^ 32) 32 = 8 from rfl, Nat.shiftRight_eq_div_pow, show 8188 = (2 ^ 11 - 1) * 2 ^ 2 from rfl, and_mid]; omega
  · rw [ha3, a_and, a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, show 4092 = (2 ^ 10 - 1) * 2 ^ 2 from rfl, and_mid]; omega
theorem mask3 {K x : Nat} (hK : K < 2 ^ 32) : AluOp.apply (.and 32) [K, 4292870144] = K / 2 ^ 21 * 2 ^ 21 ∧ AluOp.apply (.and 32) [K, 4294966272] = K / 2 ^ 10 * 2 ^ 10 := by
  have key (m n : Nat) (hn : m + n = 32) : K &&& (2 ^ n - 1) * 2 ^ m = K / 2 ^ m * 2 ^ m := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
    by_cases h : m ≤ i
    · rw [show i - m + m = i by omega]
      by_cases h2 : i < 32
      · simp [h, show i - m < n by omega]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hK (Nat.pow_le_pow_right (by decide) (by omega)))]; simp
    · simp [h]
  constructor
  · rw [a_and, show 4292870144 = (2 ^ 11 - 1) * 2 ^ 21 from rfl, key 21 11 rfl]; omega
  · rw [a_and, show 4294966272 = (2 ^ 22 - 1) * 2 ^ 10 from rfl, key 10 22 rfl]; omega

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

theorem regs7 {q : Nat} (hq : q < 1024) : v2 k (th h (blk h hρ 0) q) = q ∧ z4 (th h (blk h hρ 0) q) = 1280 + 4 * q ∧ v54 k (th h (blk h hρ 0) q) = 4 * q ∧ v2244 k (th h (blk h hρ 0) q) = 8 * q ∧ v1342 k (th h (blk h hρ 0) q) = 2 * q := by
  have hv : v2 k (th h (blk h hρ 0) q) = q := th_val h hq
  have hw := win0 h _ (rk0 h hρ (q := q))
  have e74 : v54 k (th h (blk h hρ 0) q) = 4 * q := by rw [v54, hv, a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]; omega
  refine ⟨hv, ?_, e74, ?_, ?_⟩
  · rw [z4, v50, e74, hw, a_add]; omega
  · rw [v2244, hv, a_mulWide]; omega
  · rw [v1342, hv, a_shl, show Nat.min (1 % 2 ^ 32) 32 = 1 from rfl]; omega

theorem vs7 {q : Nat} (hq : q < 1024) :
    (v393 k (th h (blk h hρ 0) q) = ind (q % 32 < 1) ∧ v398 k (th h (blk h hρ 0) q) = ind (q % 32 < 2) ∧ v403 k (th h (blk h hρ 0) q) = ind (q % 32 < 4) ∧ v408 k (th h (blk h hρ 0) q) = ind (q % 32 < 8) ∧ v413 k (th h (blk h hρ 0) q) = ind (q % 32 < 16) ∧ v416 k (th h (blk h hρ 0) q) = ind (¬q % 32 = 31)) ∧
      v70898 k (th h (blk h hρ 0) q) = ind (q / 32 < q % 32) := by
  obtain ⟨-, -, -, e77, e78⟩ := adr8069 h hρ hq
  simp only [v393, v398, v403, v408, v413, v416, v70898, e77, e78]
  refine ⟨⟨?_, c_ltu h hρ (by omega) (by omega), c_ltu h hρ (by omega) (by omega), c_ltu h hρ (by omega) (by omega), c_ltu h hρ (by omega) (by omega), ?_⟩, ?_⟩
  · rw [a_eq]; exact ind_iff (by omega)
  · rw [a_ne]; exact ind_iff (by omega)
  · rw [a_gtu]; exact ind_iff (by omega)

/-- The rescan's first tree, with its numbers. -/
theorem T20559_next {q F L : Nat} (hq : q < 1024) (hL : 2048 < L ∧ L ≤ 16384) : (T20559 (t := th h (blk h hρ 0) q) F L L).next [] = T20580 (t := th h (blk h hρ 0) q) F F L L (m4 L) (m4 L + q) ((m4 L + (2 ^ 32 - 1 - 4 * q)) % 2 ^ 32) ((m4 L + (2 ^ 32 - 1 - 4 * q)) % 2 ^ 32 / 4096) 1023 1 1 1 0 (z4 (th h (blk h hρ 0) q)) q := by
  obtain ⟨r1, -, r3, -⟩ := regs7 h hρ hq
  have e1 : AluOp.apply (.and 32) [L, 32764] = m4 L := by rw [a_and, show 32764 = (2 ^ 13 - 1) * 2 ^ 2 from rfl, and_mid]; omega
  have e2 : AluOp.apply (.add 32) [m4 L, q] = m4 L + q := ad_eq (by omega)
  have e3 : AluOp.apply (.add 32) [m4 L + q, 1024] = m4 L + q + 1024 := ad_eq (by omega)
  have e4 : AluOp.apply (.max 32 false) [L, m4 L + q + 1024] = m4 L + q + 1024 := by
    simp only [AluOp.apply, Cmp.on, Cmp.test, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt (show L < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show m4 L + q + 1024 < 2 ^ 32 by omega), decide_eq_true_eq]
    split <;> omega
  have e5 : v2152 k (th h (blk h hρ 0) q) = 2 ^ 32 - 1 - q := by rw [v2152, r1]; simp only [AluOp.apply]; rw [Nat.mod_eq_of_lt (by omega)]
  have e6 : AluOp.apply (.sub 32) [AluOp.apply (.add 32) [m4 L + q + 1024, 2 ^ 32 - 1 - q], m4 L] = 1023 := by
    rw [a_add, show (m4 L + q + 1024 + (2 ^ 32 - 1 - q)) % 2 ^ 32 = m4 L + 1023 by omega]
    exact (sb_eq (x := m4 L + 1023) (y := m4 L) (by omega) (by omega)).trans (by omega)
  have e7 : AluOp.apply (.add 32) [AluOp.apply (.shr 32 false) [1023, 10], 1] = 1 := by decide
  have e8 : AluOp.apply (.add 32) [m4 L, v2938 k (th h (blk h hρ 0) q)] = (m4 L + (2 ^ 32 - 1 - 4 * q)) % 2 ^ 32 := by
    rw [v2938, r3, a_add]; simp only [AluOp.apply]; rw [Nat.mod_eq_of_lt (show 4 * q < 2 ^ 32 by omega)]
  have e9 (x : Nat) (hx : x < 2 ^ 32) : AluOp.apply (.shr 32 false) [x, 12] = x / 4096 := by
    rw [a_shr, Nat.mod_eq_of_lt hx, show Nat.min (12 % 2 ^ 32) 32 = 12 from rfl, Nat.shiftRight_eq_div_pow]
  unfold T20559 Tree.next
  simp only [r1, e1, e2, e3, e4, e5, e6, e7, e8, e9 _ (Nat.mod_lt _ (by decide))]
  rfl
end
end Lachesis.TopK
