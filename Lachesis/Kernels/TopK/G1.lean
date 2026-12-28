import Kernels.TopK.Keys

/-! # A score's ten-bit bin and its exact key, by its 16 bits -/

namespace Lachesis.TopK
open Front Lachesis.Float

/-- `n / 2 ^ s`, to the nearest, half to even. -/
def rne (n s : Nat) : Nat := n / 2 ^ s + if 2 ^ s < 2 * (n % 2 ^ s) ∨ 2 * (n % 2 ^ s) = 2 ^ s ∧ n / 2 ^ s % 2 = 1 then 1 else 0
/-- The half that a score without its sign, 8 bits of exponent and 7 of mantissa, rounds to. -/
def hf (a : Nat) : Nat := if 18304 ≤ a then 31744 else if 14464 ≤ a then (a - 14336) * 8 else if 14080 ≤ a then (128 + a % 128) * 2 ^ (a / 128 - 110) else if 13056 ≤ a then rne (128 + a % 128) (110 - a / 128) else 0
/-- The place of a score in the order of all scores, NaNs last. -/
def rk16 (x : Nat) : Nat := if x < 32768 then x + 32768 else if x ≤ 65408 then 65535 - x else x
/-- The half at a place of the order, turned about: larger for larger scores. -/
def hkr (t : Nat) : Nat := if t < 32768 then 32767 - hf (32767 - t) else if 65408 < t then 65535 else hf (t - 32768) + 32768
/-- The half there as a long row's key has it: the magnitude above or below 32768, so that both zeros are one. -/
def hkz (t : Nat) : Nat := if t < 32768 then 32768 - hf (32767 - t) else if 65408 < t then 65535 else hf (t - 32768) + 32768
/-- The ten-bit bin there. -/
def bnr (t : Nat) : Nat := hkz t / 64
/-- **The ten-bit bin of the score of 16 bits `x`.** -/
def sbn (x : Nat) : Nat := bnr (rk16 x)

theorem ek_rk {x : Nat} (hx : x < 65536) : ek x / 65536 = rk16 x := by unfold ek rk16; split <;> [omega; (split <;> omega)]
theorem rk_lt {x : Nat} (hx : x < 65536) : rk16 x < 65536 := by unfold rk16; split <;> [omega; (split <;> omega)]
theorem ek_lt {x : Nat} (hx : x < 65536) : ek x < 2 ^ 32 := by unfold ek; split <;> [omega; (split <;> omega)]

set_option maxRecDepth 100000 in
theorem hkr_step : allB (fun t => decide (hkr t ≤ hkr (t + 1))) 16 0 = true := by decide +kernel
theorem hkr_mono {s t : Nat} (h : s ≤ t) (ht : t ≤ 65536) : hkr s ≤ hkr t := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step t _ ih => exact (ih (by omega)).trans (of_decide_eq_true (allB_all hkr_step t (Nat.zero_le _) (by omega)))
set_option maxRecDepth 100000 in
theorem hkz_step : allB (fun t => decide (hkz t ≤ hkz (t + 1))) 16 0 = true := by decide +kernel
theorem hkz_mono {s t : Nat} (h : s ≤ t) (ht : t ≤ 65536) : hkz s ≤ hkz t := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step t _ ih => exact (ih (by omega)).trans (of_decide_eq_true (allB_all hkz_step t (Nat.zero_le _) (by omega)))
theorem bnr_mono {s t : Nat} (h : s ≤ t) (ht : t ≤ 65536) : bnr s ≤ bnr t := Nat.div_le_div_right (hkz_mono h ht)

/-- The turned halves follow the exact order. -/
theorem hk_mono {x y : Nat} (hx : x < 65536) (hy : y < 65536) (h : ek x ≤ ek y) : hkr (rk16 x) ≤ hkr (rk16 y) := by
  have := Nat.div_le_div_right (c := 65536) h
  rw [ek_rk hx, ek_rk hy] at this
  exact hkr_mono this (Nat.le_of_lt (rk_lt hy))
/-- **The bins follow the exact order.** -/
theorem sbn_mono {x y : Nat} (hx : x < 65536) (hy : y < 65536) (h : ek x ≤ ek y) : sbn x ≤ sbn y := by
  have := Nat.div_le_div_right (c := 65536) h
  rw [ek_rk hx, ek_rk hy] at this
  exact bnr_mono this (Nat.le_of_lt (rk_lt hy))
theorem ek_lt_of_sbn {x y : Nat} (hx : x < 65536) (hy : y < 65536) (h : sbn x < sbn y) : ek x < ek y := by
  by_contra hn; have := sbn_mono hy hx (Nat.le_of_not_lt hn); omega

theorem sbn_lt {x : Nat} (hx : x < 65536) : sbn x < 1024 :=
  (bnr_mono (Nat.le_of_lt_succ (rk_lt hx)) (by decide : 65535 ≤ 65536)).trans_lt (by decide +kernel : bnr 65535 < 1024)

/-- The half that a score rounds to, with its sign. -/
def hs (x : Nat) : Nat := hf (x % 32768) + 32768 * (x / 32768)
/-- The score with its sign turned, and what the model's negation gives for a score at the top of a word. -/
def ngv (x : Nat) : Nat := if x < 32768 then x + 32768 else x - 32768
def ngOk (x : Nat) : Bool := match f32.round .rn false false (Arith.neg.eval .rn [f32.ex false (x * 65536)]) with
  | some y => decide (x % 32768 ≤ 32640) && y == ngv x * 65536
  | none => decide (32640 < x % 32768)
def hsOk (x : Nat) : Bool := decide (32640 < x % 32768) || match half (x * 65536) with | some h => h == hs x | none => false
end Lachesis.TopK
#print axioms Lachesis.TopK.sbn_lt
