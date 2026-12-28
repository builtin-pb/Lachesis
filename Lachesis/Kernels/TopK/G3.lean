import Kernels.TopK.G2

/-! # The bins that the text computes are the scores' own -/

namespace Lachesis.TopK
open Front Lachesis.Float
variable {k : KLaunch} {d : KDecoded}

/-- A half turned about: larger for larger scores. -/
def tn (y : Nat) : Nat := if 32768 ≤ y then 65535 - y else y + 32768
theorem tn_bit {y i : Nat} (hy : y < 65536) (hi : i < 16) : (tn y).testBit i = ((i == 15 || y.testBit 15) ^^ y.testBit i) := by
  have h15 : y.testBit 15 = decide (32768 ≤ y) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]; omega
  unfold tn
  split
  · rename_i h
    rw [h15, decide_eq_true h, Bool.or_true, show 65535 - y = 2 ^ 16 - (y + 1) by omega, Nat.testBit_two_pow_sub_succ (by omega), decide_eq_true hi]; simp
  · rename_i h
    rw [h15, decide_eq_false h, Bool.or_false, Nat.add_comm, show 32768 = 2 ^ 15 from rfl]
    by_cases e : i = 15
    · subst e; rw [Nat.testBit_two_pow_add_eq]; simp
    · rw [Nat.testBit_two_pow_add_gt (by omega), beq_eq_false_iff_ne.2 e]; simp

set_option maxRecDepth 100000 in
theorem hf_all : allB (fun a => decide (hf a ≤ 31744)) 15 0 = true := by decide +kernel
theorem hs_lt {x : Nat} (hx : x < 65536) : hs x < 65536 := by
  have := of_decide_eq_true (allB_all hf_all (x % 32768) (Nat.zero_le _) (by omega)); unfold hs; omega
/-- That half is the turned one, all ones for a NaN. -/
theorem hk_tn {x : Nat} (hx : x < 65536) : hkr (rk16 x) = if 32640 < x % 32768 then 65535 else tn (hs x) := by
  have := of_decide_eq_true (allB_all hf_all (x % 32768) (Nat.zero_le _) (by omega))
  unfold hkr rk16
  by_cases h1 : x < 32768
  · rw [ite_eq_left h1, ite_eq_right (by omega)]
    have e : x % 32768 = x := by omega
    split
    · rw [ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega)]; unfold tn hs; rw [show x / 32768 = 0 by omega, ite_eq_right (by omega), e, Nat.add_sub_cancel]
  · rw [ite_eq_right h1]
    split
    · have e : 32767 - (65535 - x) = x % 32768 := by omega
      rw [ite_eq_left (by omega), ite_eq_right (by omega), e]; unfold tn hs; rw [ite_eq_left (by omega)]; omega
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]

/-- A NaN's bin is the last. -/
theorem sbn_nan {x : Nat} (hx : x < 65536) (hn : 32640 < x % 32768) : sbn x = 1023 := by
  have : 65408 < rk16 x := by unfold rk16; split_ifs <;> omega
  unfold sbn bnr hkz; rw [ite_eq_right (by omega), ite_eq_left this]

set_option maxRecDepth 100000 in
theorem nan_all : (allB (fun x => decide (x % 32768 ≤ 32640) || (half (x * 65536)).isNone) 7 32640 && allB (fun x => decide (x % 32768 ≤ 32640) || (half (x * 65536)).isNone) 7 65408) = true := by decide +kernel
theorem half_nan {x : Nat} (hx : x < 65536) (hn : 32640 < x % 32768) : half (x * 65536) = none := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 nan_all
  have : (decide (x % 32768 ≤ 32640) || (half (x * 65536)).isNone) = true := by
    rcases Nat.lt_or_ge x 32768 with h | h
    · exact allB_all h1 x (by omega) (by omega)
    · exact allB_all h2 x (by omega) (by omega)
  rw [decide_eq_false (by omega), Bool.false_or, Option.isNone_iff_eq_none] at this; exact this

/-- What `min.NaN` leaves of a score's half: its own, or the one NaN; turned, it is the key's. -/
theorem fixed_half {v : Nat} (h : v < 65536) : fixed (half (v * 65536)) < 65536 ∧ tn (fixed (half (v * 65536))) = hkr (rk16 v) := by
  rw [hk_tn h]
  split
  · rw [half_nan h ‹_›]; exact ⟨by decide, by decide⟩
  · rw [half_eq h (by omega)]
    have h1 := hs_lt h
    have h2 := of_decide_eq_true (allB_all hf_all (v % 32768) (Nat.zero_le _) (by omega))
    have e : fixed (some (hs v)) = hs v := by change nan1 (hs v) = _; unfold nan1; rw [ite_eq_right (by unfold hs; omega)]; omega
    rw [e]; exact ⟨h1, rfl⟩
/-- What the conversion of two scores gives, half by half. -/
theorem cv_half {v0 v1 x : Nat} (h0 : v0 < 65536) (h1 : v1 < 65536) (hx : cvF.gives (cvI (v0 + 65536 * v1)) x = true) : nan1 x = fixed (half (v0 * 65536)) ∧ nan1 (x / 65536) = fixed (half (v1 * 65536)) := by
  have g0 : AluOp.apply (.shl 32) [v0 + 65536 * v1, 16] = v0 * 65536 := by rw [a_shl, show Nat.min (16 % 2 ^ 32) 32 = 16 from rfl]; omega
  have g1 : AluOp.apply (.and 32) [v0 + 65536 * v1, 4294901760] = v1 * 65536 := by
    rw [a_and, show 4294901760 = (2 ^ 16 - 1) * 2 ^ 16 from rfl, and_high]; omega
  rcases cv_form hx (by rw [g0]) (by rw [g1]) with ⟨v, w, e0, e1, rfl⟩ | ⟨-, h⟩
  · have lt {v v0 : Nat} (h0 : v0 < 65536) (e0 : half (v0 * 65536) = some v) : v < 65536 := by
      by_cases n0 : v0 % 32768 ≤ 32640
      · rw [half_eq h0 n0] at e0; cases e0; exact hs_lt h0
      · rw [half_nan h0 (by omega)] at e0; cases e0
    have l0 := lt h0 e0; have l1 := lt h1 e1
    rw [e0, e1, ← nan1_mod, show (v + 65536 * w) % 65536 = v by omega, show (v + 65536 * w) / 65536 = w by omega]; exact ⟨rfl, rfl⟩
  · exact h

/-- A half of a pair's key is the score's turned half, all ones for a NaN. -/
theorem key_half {v0 v1 : Nat} (h0 : v0 < 65536) (h1 : v1 < 65536) (e : Nat) (he : e < 2) : key (v0 + 65536 * v1) / 65536 ^ e % 65536 = hkr (rk16 (if e = 0 then v0 else v1)) := by
  obtain ⟨x, hx⟩ := cv_some (v0 + 65536 * v1)
  rw [← key_eq hx]
  obtain ⟨c0, c1⟩ := cv_half h0 h1 hx
  obtain ⟨l0, t0⟩ := fixed_half h0; obtain ⟨l1, t1⟩ := fixed_half h1
  have b0 {i : Nat} (hi : i < 16) : (nan2 x).testBit i = (fixed (half (v0 * 65536))).testBit i := by
    have : nan2 x % 2 ^ 16 = fixed (half (v0 * 65536)) := by unfold nan2; rw [c0, c1]; omega
    rw [← this, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  have b1 {i : Nat} : (nan2 x).testBit (16 + i) = (fixed (half (v1 * 65536))).testBit i := by
    have : nan2 x / 2 ^ 16 = fixed (half (v1 * 65536)) := by unfold nan2; rw [c0, c1]; omega
    rw [← this, Nat.testBit_div_two_pow, Nat.add_comm]
  have hp : ∀ e < 2, 65536 ^ e = 2 ^ (16 * e) := by decide
  have ht {y : Nat} (hy : y < 65536) : tn y < 2 ^ 16 := by unfold tn; split <;> omega
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [hp e he, show 65536 = 2 ^ 16 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < 16
  · rw [decide_eq_true hi, Bool.true_and, ky_bit (by omega)]
    obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
    · rw [ite_eq_left rfl, ← t0, tn_bit l0 hi, ite_eq_left (by omega)]
      simp only [Nat.mul_zero, Nat.add_zero]; rw [b0 (by omega), b0 hi]
    · rw [ite_eq_right (show ¬(1 : Nat) = 0 from Nat.one_ne_zero), ← t1, tn_bit l1 hi, ite_eq_right (by omega), show i + 16 * 1 = 16 + i by omega, show 31 = 16 + 15 from rfl, b1, b1]
      rw [show (16 + i == 16 + 15) = (i == 15) by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega]
  · rw [decide_eq_false hi, Bool.false_and]
    refine (Nat.testBit_lt_two_pow (lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))).symm
    split
    · rw [← t0]; exact ht l0
    · rw [← t1]; exact ht l1

end Lachesis.TopK
#print axioms Lachesis.TopK.key_half
