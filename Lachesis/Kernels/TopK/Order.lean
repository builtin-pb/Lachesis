import Kernels.TopK.Flt

/-! # The keys' order is the numbers' -/

namespace Lachesis.TopK
open Front Lachesis.Float FloatLib.Floats.Formats.BinaryInterchange

/-- An exact value by its fields. -/
theorem ex_fields {f : Fmt} {n e r F : Nat} {s : Bool} (he : (f.model n).expField = e) (hr : (f.model n).fracField = r) (hs : (f.model n).signBit = s) (hF : f.fracWidth = F) (hb : f.exponentBias = 127)
    (hn : (f.model n).isNaN = (e == 255 && r != 0)) (hi : (f.model n).isInfinite = (e == 255 && r == 0)) :
    f.ex false n = if e = 255 then (if r = 0 then .inf s else .nan false) else .num s ((if e = 0 then 0 else 2 ^ F) + r) 1 ((max e 1 : Nat) - 127 - F) := by
  subst he hr hs hF
  unfold Fmt.ex Fmt.decode
  simp only [hn, hi, hb]
  by_cases h1 : (f.model n).expField = 255
  · by_cases h2 : (f.model n).fracField = 0 <;> simp [h1, h2]
  · have e0 : ((f.model n).expField == 255) = false := by simpa using h1
    have e1 : (if ((f.model n).expField == 0) = true then (0 : Int) else 2 ^ f.fracWidth) + ((f.model n).fracField : Int) = (((if (f.model n).expField = 0 then 0 else 2 ^ f.fracWidth) + (f.model n).fracField : Nat) : Int) := by
      by_cases h : (f.model n).expField = 0 <;> simp [h]
    have e2 (b : Bool) (a : Nat) : (if b = true then -(a : Int) else a).natAbs = a := by cases b <;> simp
    simp only [e0, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte, h1, e1, e2, Nat.cast_ofNat]

theorem sign_bit {w n : Nat} (hw : 0 < w) (hn : n < 2 ^ w) : (BitVec.ofNat w n &&& BitVec.ofNat w (2 ^ (w - 1)) != 0) = decide (2 ^ (w - 1) ≤ n) := by
  have h2 : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  have h3 : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have e : (BitVec.ofNat w n &&& BitVec.ofNat w (2 ^ (w - 1))).toNat = (n.testBit (w - 1)).toNat * 2 ^ (w - 1) := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt h2, Nat.and_two_pow]
  have ht : n.testBit (w - 1) = decide (2 ^ (w - 1) ≤ n) := by
    by_cases h : 2 ^ (w - 1) ≤ n
    · rw [decide_eq_true h, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true]
      rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
    · rw [decide_eq_false h, Nat.testBit_lt_two_pow (by omega)]
  rw [← ht]
  cases hb : n.testBit (w - 1)
  · rw [hb] at e; simp at e ⊢; exact BitVec.eq_of_toNat_eq (by simpa using e)
  · rw [hb] at e; simp only [Bool.toNat_true, Nat.one_mul] at e
    simp only [bne_iff_ne]; intro h; rw [h] at e; have := Nat.two_pow_pos (w - 1); simp at e; omega

theorem ex32 {n : Nat} (hn : n < 2 ^ 32) : f32.ex false n = if n / 2 ^ 23 % 2 ^ 8 = 255 then (if n % 2 ^ 23 = 0 then .inf (decide (2 ^ 31 ≤ n)) else .nan false) else .num (decide (2 ^ 31 ≤ n)) ((if n / 2 ^ 23 % 2 ^ 8 = 0 then 0 else 2 ^ 23) + n % 2 ^ 23) 1 ((max (n / 2 ^ 23 % 2 ^ 8) 1 : Nat) - 127 - 23) := by
  have h0 : f32.model n = Model.ofNatBits n := by unfold Fmt.model f32; simp
  have e1 : (f32.model n).expField = n / 2 ^ 23 % 2 ^ 8 := by
    rw [h0]; change ((BitVec.ofNat 32 n >>> 23) &&& BitVec.ofNat 32 255).toNat = _
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have e2 : (f32.model n).fracField = n % 2 ^ 23 := by
    rw [h0]; change (BitVec.ofNat 32 n &&& BitVec.ofNat 32 8388607).toNat = _
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    exact Nat.and_two_pow_sub_one_eq_mod _ 23
  exact ex_fields e1 e2 (by rw [h0]; exact sign_bit (w := 32) (by decide) hn) rfl rfl (by rw [← e1, ← e2]; rfl) (by rw [← e1, ← e2]; rfl)

theorem ex16 {n : Nat} (hn : n < 2 ^ 16) : bf16.ex false n = if n / 2 ^ 7 % 2 ^ 8 = 255 then (if n % 2 ^ 7 = 0 then .inf (decide (2 ^ 15 ≤ n)) else .nan false) else .num (decide (2 ^ 15 ≤ n)) ((if n / 2 ^ 7 % 2 ^ 8 = 0 then 0 else 2 ^ 7) + n % 2 ^ 7) 1 ((max (n / 2 ^ 7 % 2 ^ 8) 1 : Nat) - 127 - 7) := by
  have h0 : bf16.model n = Model.ofNatBits n := by unfold Fmt.model bf16; simp
  have e1 : (bf16.model n).expField = n / 2 ^ 7 % 2 ^ 8 := by
    rw [h0]; change ((BitVec.ofNat 16 n >>> 7) &&& BitVec.ofNat 16 255).toNat = _
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have e2 : (bf16.model n).fracField = n % 2 ^ 7 := by
    rw [h0]; change (BitVec.ofNat 16 n &&& BitVec.ofNat 16 127).toNat = _
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    exact Nat.and_two_pow_sub_one_eq_mod _ 7
  exact ex_fields e1 e2 (by rw [h0]; exact sign_bit (w := 16) (by decide) hn) rfl rfl (by rw [← e1, ← e2]; rfl) (by rw [← e1, ← e2]; rfl)

/-- The magnitude of a number's 15 bits, in units of `2 ^ (-134)`; it grows with them. -/
def mag (m : Nat) : Nat := ((if m / 128 = 0 then 0 else 128) + m % 128) * 2 ^ max (m / 128) 1
theorem mag_mono {m n : Nat} (h : m < n) : mag m < mag n := by
  unfold mag
  have hm := Nat.mod_lt m (show 0 < 128 by decide)
  rcases Nat.lt_or_eq_of_le (Nat.div_le_div_right (c := 128) h.le) with h1 | h1
  · rw [ite_eq_right (show ¬n / 128 = 0 by omega)]
    by_cases h2 : m / 128 = 0 ∧ n / 128 = 1
    · rw [h2.1, h2.2]; simp; omega
    have h3 : 2 ^ (max (m / 128) 1 + 1) ≤ 2 ^ max (n / 128) 1 := Nat.pow_le_pow_right (by decide) (by omega)
    calc _ < 256 * 2 ^ max (m / 128) 1 := Nat.mul_lt_mul_of_pos_right (by split <;> omega) (Nat.two_pow_pos _)
      _ = 128 * 2 ^ (max (m / 128) 1 + 1) := by rw [Nat.pow_succ]; omega
      _ ≤ _ := Nat.mul_le_mul (by omega) h3
  · rw [h1]; refine Nat.mul_lt_mul_of_pos_right ?_ (Nat.two_pow_pos _)
    split <;> omega
theorem mag_le {m n : Nat} (h : m ≤ n) : mag m ≤ mag n := (Nat.lt_or_eq_of_le h).elim (fun h => (mag_mono h).le) fun h => h ▸ le_rfl

/-- A score on the line, where it is no NaN. -/
noncomputable def wt (x : Nat) : WithBot (WithTop ℚ) := if x % 32768 = 32640 then (if 32768 ≤ x then ⊥ else (⊤ : WithTop ℚ)) else (((if 32768 ≤ x then -1 else 1 : ℚ) * mag (x % 32768) * 2 ^ (-134 : ℤ) : ℚ) : WithTop ℚ)

theorem num_iff {x : Nat} : Num (x * 65536) ↔ x < 65536 ∧ x % 32768 ≤ 32640 := by unfold Num; omega

theorem unit_ {N E c : Nat} : ((N * 2 ^ c : Nat) : ℚ) * 2 ^ ((E : ℤ) - 134 - c) = ((N * 2 ^ E : Nat) : ℚ) * 2 ^ (-134 : ℤ) := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  rw [show (E : ℤ) - 134 - c = -134 + E + -c by omega, zpow_add₀ h2, zpow_add₀ h2, zpow_natCast 2 E, zpow_neg 2 (c : ℤ), zpow_natCast 2 c]
  push_cast
  field_simp

theorem num16 {x : Nat} (hx : x < 65536) (h : x % 32768 ≤ 32640) : line_ (bf16.ex false x) = wt x ∧ Plain1 (bf16.ex false x) := by
  rw [ex16 hx]; unfold wt
  by_cases h1 : x % 32768 = 32640
  · rw [ite_eq_left (show x / 2 ^ 7 % 2 ^ 8 = 255 by omega), ite_eq_left (show x % 2 ^ 7 = 0 by omega), ite_eq_left h1]
    exact ⟨by simp [line_], trivial⟩
  · rw [ite_eq_right (show ¬x / 2 ^ 7 % 2 ^ 8 = 255 by omega), ite_eq_right h1]
    refine ⟨?_, rfl⟩
    have := unit_ (N := (if x % 32768 / 128 = 0 then 0 else 128) + x % 32768 % 128) (E := max (x % 32768 / 128) 1) (c := 0)
    unfold line_ mag
    simp only [decide_eq_true_eq, show x / 2 ^ 7 % 2 ^ 8 = x % 32768 / 128 by omega, show x % 2 ^ 7 = x % 32768 % 128 by omega, mul_assoc, ← this]
    simp only [pow_zero, Nat.mul_one, Nat.cast_zero, sub_zero, show (2 : Nat) ^ 7 = 128 from rfl, show (2 : Nat) ^ 15 = 32768 from rfl]
    congr 5; push_cast; omega

theorem num32 {x : Nat} (hx : x < 65536) (h : x % 32768 ≤ 32640) : pl (x * 65536) = wt x := by
  unfold pl; rw [ex32 (by omega)]; unfold wt
  by_cases h1 : x % 32768 = 32640
  · rw [ite_eq_left (show x * 65536 / 2 ^ 23 % 2 ^ 8 = 255 by omega), ite_eq_left (show x * 65536 % 2 ^ 23 = 0 by omega), ite_eq_left h1]
    simp only [line_, decide_eq_true_eq, show 2 ^ 31 ≤ x * 65536 ↔ 32768 ≤ x by omega]
  · rw [ite_eq_right (show ¬x * 65536 / 2 ^ 23 % 2 ^ 8 = 255 by omega), ite_eq_right h1]
    have := unit_ (N := (if x % 32768 / 128 = 0 then 0 else 128) + x % 32768 % 128) (E := max (x % 32768 / 128) 1) (c := 16)
    unfold line_ mag
    simp only [decide_eq_true_eq, show 2 ^ 31 ≤ x * 65536 ↔ 32768 ≤ x by omega, show x * 65536 / 2 ^ 23 % 2 ^ 8 = x % 32768 / 128 by omega, mul_assoc, ← this]
    have e : (if x % 32768 / 128 = 0 then 0 else 2 ^ 23) + x * 65536 % 2 ^ 23 = ((if x % 32768 / 128 = 0 then 0 else 128) + x % 32768 % 128) * 2 ^ 16 := by split <;> omega
    rw [e]
    congr 5; push_cast; omega

theorem unit_pos : (0 : ℚ) < 2 ^ (-134 : ℤ) := zpow_pos (by norm_num) _
theorem wt_mono {x y : Nat} (hx : x < 65536) (hy : y < 65536) (nx : x % 32768 ≤ 32640) (ny : y % 32768 ≤ 32640) (h : ek x ≤ ek y) : wt x ≤ wt y := by
  have hs : (x < 32768 ∧ y < 32768 ∧ x ≤ y) ∨ (32768 ≤ x ∧ y < 32768) ∨ (32768 ≤ x ∧ 32768 ≤ y ∧ y ≤ x) := by unfold ek at h; split_ifs at h <;> omega
  have up {a b : ℚ} (h : a ≤ b) : ((a : WithTop ℚ) : WithBot (WithTop ℚ)) ≤ ((b : WithTop ℚ) : WithBot (WithTop ℚ)) := WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 h)
  have mg {a b : Nat} (h : a ≤ b) : (mag a : ℚ) * 2 ^ (-134 : ℤ) ≤ mag b * 2 ^ (-134 : ℤ) := mul_le_mul_of_nonneg_right (by exact_mod_cast mag_le h) unit_pos.le
  have ge (a : Nat) : (0 : ℚ) ≤ mag a * 2 ^ (-134 : ℤ) := mul_nonneg (by positivity) unit_pos.le
  unfold wt
  by_cases h1 : x % 32768 = 32640 <;> by_cases h2 : y % 32768 = 32640 <;> simp only [h1, h2, ↓reduceIte]
  · rcases hs with hs | hs | hs
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_left (by omega)]; exact bot_le
    · rw [ite_eq_left (by omega)]; exact bot_le
  · rcases hs with hs | hs | hs
    · omega
    · rw [ite_eq_left (by omega)]; exact bot_le
    · rw [ite_eq_left (by omega)]; exact bot_le
  · rcases hs with hs | hs | hs
    · rw [ite_eq_right (show ¬32768 ≤ y by omega)]; exact WithBot.coe_le_coe.2 le_top
    · rw [ite_eq_right (show ¬32768 ≤ y by omega)]; exact WithBot.coe_le_coe.2 le_top
    · omega
  · refine up ?_
    rcases hs with hs | hs | hs
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), one_mul, one_mul]; exact mg (by omega)
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; have := ge (x % 32768); have := ge (y % 32768); linarith
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; have := mg (show y % 32768 ≤ x % 32768 by omega); linarith

theorem wt_inj {x y : Nat} (nx : x % 32768 ≤ 32640) (ny : y % 32768 ≤ 32640) (hs : x < 32768 ↔ y < 32768) (hx : x < 65536) (hy : y < 65536) (h : wt x = wt y) : x = y := by
  have key {a b : Nat} (h : (mag a : ℚ) * 2 ^ (-134 : ℤ) = mag b * 2 ^ (-134 : ℤ)) : a = b := by
    have h := mul_right_cancel₀ unit_pos.ne' h
    have h : mag a = mag b := by exact_mod_cast h
    rcases Nat.lt_trichotomy a b with h1 | h1 | h1
    · have := mag_mono h1; omega
    · exact h1
    · have := mag_mono h1; omega
  have hn {q : ℚ} : ((q : WithTop ℚ) : WithBot (WithTop ℚ)) ≠ ((⊤ : WithTop ℚ) : WithBot (WithTop ℚ)) := fun h => WithTop.coe_ne_top (WithBot.coe_injective h)
  have hb {q : ℚ} : ((q : WithTop ℚ) : WithBot (WithTop ℚ)) ≠ ⊥ := WithBot.coe_ne_bot
  unfold wt at h
  by_cases h1 : x % 32768 = 32640 <;> by_cases h2 : y % 32768 = 32640 <;> simp only [h1, h2, ↓reduceIte] at h
  · omega
  · split at h <;> [exact (hb h.symm).elim; exact (hn h.symm).elim]
  · split at h <;> split at h <;> first | exact (hb h).elim | exact (hn h).elim
  · have h := WithTop.coe_injective (WithBot.coe_injective h)
    have : x % 32768 = y % 32768 := by
      by_cases h3 : 32768 ≤ x
      · rw [ite_eq_left h3, ite_eq_left (by omega)] at h; exact key (by linarith)
      · rw [ite_eq_right h3, ite_eq_right (by omega)] at h; exact key (by linarith)
    omega

section
variable {x y : Nat} (hx : x < 65536) (hy : y < 65536)
include hx

/-- The kernel's key of a score's 32 bits is the score's. -/
theorem tk_ek : tk (x * 65536) = ek x := by
  have h31 : (x * 65536) ||| 2147483648 = if 32768 ≤ x then x * 65536 else x * 65536 + 2147483648 := by
    split
    · refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_or, show (2147483648 : Nat) = 2 ^ 31 from rfl, Nat.testBit_two_pow]
      by_cases hi : 31 = i
      · subst hi
        rw [Nat.testBit_eq_decide_div_mod_eq, show x * 65536 / 2 ^ 31 % 2 = 1 by omega]; rfl
      · simp [hi]
    · rw [Nat.or_comm, show (2147483648 : Nat) = 2 ^ 31 * 1 from rfl, ← Nat.two_pow_add_eq_or_of_lt (show x * 65536 < 2 ^ 31 by omega)]; omega
  unfold tk ek
  rw [a_gts, a_sel_ind, a_or, h31]
  simp only [AluOp.apply, toInt_eq (show x * 65536 < 2 ^ 32 by omega), toInt_eq (show 4286578688 < 2 ^ 32 by decide)]
  split_ifs <;> omega

include hy
/-- Of two numbers the larger has the larger key. -/
theorem ek_lt_of_pl (nx : Num (x * 65536)) (ny : Num (y * 65536)) (h : pl (y * 65536) < pl (x * 65536)) : ek y < ek x := by
  have nx := (num_iff.1 nx).2; have ny := (num_iff.1 ny).2
  rw [num32 hx nx, num32 hy ny] at h
  by_contra hn
  exact absurd (wt_mono hx hy nx ny (Nat.le_of_not_lt hn)) (not_le.2 h)
/-- Equal numbers of one sign have one key. -/
theorem ek_eq_of_pl (nx : Num (x * 65536)) (ny : Num (y * 65536)) (h : pl (x * 65536) = pl (y * 65536)) (hs : x < 32768 ↔ y < 32768) : ek x = ek y := by
  have nx := (num_iff.1 nx).2; have ny := (num_iff.1 ny).2
  rw [num32 hx nx, num32 hy ny] at h
  rw [wt_inj nx ny hs hx hy h]
/-- **A score of no larger key is no greater.** -/
theorem noMore_of_ek (h : ek x ≤ ek y) : NoMore x y := by
  by_cases ny : y % 32768 ≤ 32640
  · have nx : x % 32768 ≤ 32640 := by
      by_contra hn
      unfold ek at h; split_ifs at h <;> omega
    obtain ⟨e1, p1⟩ := num16 hx nx; obtain ⟨e2, p2⟩ := num16 hy ny
    left
    rw [cmp_line p1 p2, e1, e2]
    rcases lt_or_eq_of_le (wt_mono hx hy nx ny h) with h | h
    · rw [compare_lt_iff_lt.2 h]; simp
    · rw [h, compare_eq_iff_eq.2 rfl]; simp
  · right
    rw [ex16 hy, ite_eq_left (by omega), ite_eq_right (by omega)]
end
end Lachesis.TopK
#print axioms Lachesis.TopK.noMore_of_ek
