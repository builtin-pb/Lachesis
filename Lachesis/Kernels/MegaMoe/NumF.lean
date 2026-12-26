import Kernels.MegaMoe.Layer
import Proofs.Kit.Value.Round.Compare
import Proofs.Kit.Value.Exact
import Proofs.Kit.Value.Packed

/-! # The epilogue's arithmetic: one instruction on one number

The codes of floats that are not negative are ordered as the floats are, so the larger of two is the larger code, and a NaN gives way: the largest of some magnitudes is one number, in whatever order they are met. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Lachesis.MegaMoe.Num
open Lachesis.Float
open FloatLib.Floats.Formats.BinaryInterchange

/-- The word of infinity; above it, up to the sign, are the NaNs. -/
def top : ℕ := 0x7F800000

/-- What a code without its sign stands for. -/
def coded (s : Bool) (c : ℕ) : Ex :=
  if c < top then .num s ((if c / 2 ^ 23 = 0 then 0 else 2 ^ 23) + c % 2 ^ 23) 1 ((max (c / 2 ^ 23) 1 : ℕ) - (127 : ℤ) - 23) else if c = top then .inf s else .nan false

private theorem high_fields {x : ℕ} {s : Bool} {r : ℕ} (hr : r < 2 ^ 23) (hx : x % 2 ^ 32 = (if s then 2 ^ 31 else 0) + (255 * 2 ^ 23 + r)) :
    (f32.model x).signBit = s ∧ (f32.model x).expField = 255 ∧ (f32.model x).fracField = r := by
  have hv : (f32.model x).toNatBits = x % 2 ^ 32 := by
    change x / 2 ^ 0 % 2 ^ 32 = _; rw [pow_zero, Nat.div_one]
  rw [Model.expField_eq_internal_apply, Model.fracField_eq_internal_apply, Model.Internal.expField, Model.Internal.fracField, hv, Nat.shiftRight_eq_div_pow, show f32.expAllOnesNat = 2 ^ 8 - 1 from rfl, show f32.fracMaskNat = 2 ^ 23 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  have hs := Model.signBit_eq_true_iff_signMaskNat_le (f32.model x)
  rw [hv] at hs
  change _ ↔ 2 ^ 31 ≤ x % 2 ^ 32 at hs
  change _ ∧ x % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 = 255 ∧ x % 2 ^ 32 % 2 ^ 23 = r
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx <;> constructor
  · exact Bool.eq_false_iff.mpr (fun ht => by have := hs.mp ht; omega)
  · omega
  · exact hs.mpr (by omega)
  · omega

theorem ex_coded {x : ℕ} {s : Bool} {c : ℕ} (hc : c < 2 ^ 31) (hx : x % 2 ^ 32 = (if s then 2 ^ 31 else 0) + c) : f32.ex false x = coded s c := by
  unfold coded
  by_cases h : c < top
  · rw [ite_eq_left h]
    have he : c / 2 ^ 23 < 2 ^ f32.expWidth - 1 := by show _ < 255; unfold top at h; omega
    have hr : c % 2 ^ 23 < 2 ^ f32.fracWidth := by show _ < 8388608; omega
    have word : x % 2 ^ f32.bits = f32.sign s + (c / 2 ^ 23 * 2 ^ f32.fracWidth + c % 2 ^ 23) := by
      show x % 2 ^ 32 = (if s then 2 ^ 31 else 0) + (c / 2 ^ 23 * 2 ^ 23 + c % 2 ^ 23); rw [hx, Nat.div_add_mod']
    have := Fmt.ex_fields (f := f32) (.inr (.inr rfl)) he hr word
    exact this
  · rw [ite_eq_right h]
    obtain ⟨h1, h2, h3⟩ := high_fields (x := x) (s := s) (r := c - 255 * 2 ^ 23) (by unfold top at h; omega) (by have : 255 * 2 ^ 23 + (c - 255 * 2 ^ 23) = c := (by unfold top at h; omega); rw [hx, this])
    have nan : (f32.model x).isNaN = ((f32.model x).expField == 255 && (f32.model x).fracField != 0) := rfl
    have inf : (f32.model x).isInfinite = ((f32.model x).expField == 255 && (f32.model x).fracField == 0) := rfl
    rw [h2, h3] at nan inf
    unfold top at h ⊢
    by_cases e : c = 0x7F800000
    · subst e; simp [Fmt.ex, Fmt.decode, nan, inf, h1]
    · have : c - 255 * 2 ^ 23 ≠ 0 := by omega
      rw [ite_eq_right e]
      have nan : (f32.model x).isNaN = true := by rw [nan]; simpa using this
      simp [Fmt.ex, Fmt.decode, nan]

/-- Codes are ordered as their floats. -/
theorem coded_lt {x y : ℕ} (h : x < y) (hy : y < top) : ((coded false x).toRat : ℝ) < (coded false y).toRat := by
  unfold coded
  rw [ite_eq_left (h.trans hy), ite_eq_left hy, num_value, num_value]
  simp only [Bool.false_eq_true, ite_false, one_mul, Nat.cast_one, div_one]
  set N := (if x / 2 ^ 23 = 0 then 0 else 2 ^ 23) + x % 2 ^ 23 with hN
  set M := (if y / 2 ^ 23 = 0 then 0 else 2 ^ 23) + y % 2 ^ 23 with hM
  set a := max (x / 2 ^ 23) 1 with ha
  set b := max (y / 2 ^ 23) 1 with hb
  have key : a = b ∧ N < M ∨ a < b ∧ N < 2 ^ 24 ∧ 2 ^ 23 ≤ M := by
    rw [ha, hb, hN, hM]; split_ifs <;> omega
  rcases key with ⟨e, lt⟩ | ⟨e, h1, h2⟩
  · rw [e]; exact mul_lt_mul_of_pos_right (Nat.cast_lt.2 lt) (by positivity)
  · have p1 : (N : ℝ) < 2 ^ 24 := by exact_mod_cast h1
    have p2 : (2 : ℝ) ^ 23 ≤ M := by exact_mod_cast h2
    have pow : (2 : ℝ) * 2 ^ ((a : ℤ) - 127 - 23) ≤ 2 ^ ((b : ℤ) - 127 - 23) := by
      rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have pos : (0 : ℝ) < 2 ^ ((a : ℤ) - 127 - 23) := by positivity
    calc (N : ℝ) * 2 ^ ((a : ℤ) - 127 - 23) < 2 ^ 24 * 2 ^ ((a : ℤ) - 127 - 23) := mul_lt_mul_of_pos_right p1 pos
      _ = 2 ^ 23 * (2 * 2 ^ ((a : ℤ) - 127 - 23)) := by ring
      _ ≤ M * 2 ^ ((b : ℤ) - 127 - 23) := mul_le_mul p2 pow (by positivity) (by positivity)

/-- A word without its sign, and whether it is no NaN. -/
theorem ex_code {c : ℕ} (hc : c < 2 ^ 31) : f32.ex false c = coded false c := ex_coded hc (by rw [Nat.mod_eq_of_lt (by omega)]; simp)

theorem coded_round {c : ℕ} (hc : c ≤ top) : f32.round .rn false false (coded false c) = some c := by
  rcases Nat.lt_or_eq_of_le hc with h | rfl
  · rw [← ex_code (h.trans (by decide)), f32_round_ex _ (h.trans (by decide))]
    rw [ex_code (h.trans (by decide)), coded, ite_eq_left h]; rfl
  · decide +kernel

/-- **The larger of two**, the first being no NaN: the larger code, a NaN giving way. -/
theorem larger_iff {x y z : ℕ} (hx : x ≤ top) (sign : y < 2 ^ 31 ∨ f32.ex false y = .nan false) : Larger x y z ↔ z = if y ≤ top then max x y else x := by
  have ex_x := ex_code (hx.trans_lt (by decide))
  have res : ∀ w ≤ top, (Arith.pick true false 2).eval .rn ([x, y].map (f32.ex false)) = coded false w → (Larger x y z ↔ z = w) := fun w hw e =>
    AluOp.gives_flt_some (by rw [ite_eq_right (by simp), e]; exact coded_round hw)
  have nan : f32.ex false y = .nan false → (Larger x y z ↔ z = x) := fun e => res x hx (by
    simp only [List.map_cons, List.map_nil, Arith.eval, List.foldl_cons, List.foldl_nil, ex_x, e]
    unfold coded
    by_cases h1 : x < top
    · rw [ite_eq_left h1]; rfl
    · rw [ite_eq_right h1, ite_eq_left (by omega)]; rfl)
  rcases sign with hs | hs
  swap
  · rw [nan hs]; split
    · next le => rw [ex_code (le.trans_lt (by decide)), coded] at hs; split_ifs at hs; omega
    · rfl
  by_cases le : y ≤ top
  swap; · rw [ite_eq_right le]; exact nan (by rw [ex_code hs, coded, ite_eq_right (by omega), ite_eq_right (by omega)])
  rw [ite_eq_left le]
  have ex_y := ex_code hs
  have cmp : (coded false x).cmp (coded false y) = some (compare x y) := by
    by_cases tx : x < top <;> by_cases ty : y < top
    · have fin {c : ℕ} (h : c < top) : (f32.ex false c).fin = true := by rw [ex_code (h.trans (by decide)), coded, ite_eq_left h]; rfl
      rw [← ex_x, ← ex_y, f32_cmp (fin tx) (fin ty), ex_x, ex_y]
      rcases lt_trichotomy x y with h | rfl | h
      · rw [compare_lt_iff_lt.2 (coded_lt h ty), compare_lt_iff_lt.2 h]
      · simp
      · rw [compare_gt_iff_gt.2 (coded_lt h tx), compare_gt_iff_gt.2 h]
    · obtain rfl : y = top := by omega
      rw [compare_lt_iff_lt.2 tx, coded, ite_eq_left tx]; rfl
    · obtain rfl : x = top := by omega
      rw [compare_gt_iff_gt.2 ty]; unfold coded; rw [ite_eq_left ty]; rfl
    · obtain rfl : x = top := by omega
      obtain rfl : y = top := by omega
      rw [compare_eq_iff_eq.2 rfl]; rfl
  refine res _ (max_le hx le) ?_
  simp only [List.map_cons, List.map_nil, Arith.eval, List.foldl_cons, List.foldl_nil, ex_x, ex_y, Ex.pick, cmp]
  have pos : (coded false x).isNeg = false := by unfold coded; split_ifs <;> rfl
  rcases lt_trichotomy x y with h | rfl | h
  · rw [compare_lt_iff_lt.2 h, max_eq_right h.le]; rfl
  · rw [compare_eq_iff_eq.2 rfl, max_self]; simp
  · rw [compare_gt_iff_gt.2 h, max_eq_left h.le]; rfl

/-- The code of a number's magnitude; 0 for a NaN. -/
def mag (a : ℕ) : ℕ := if a % 2 ^ 31 ≤ top then a % 2 ^ 31 else 0
theorem mag_le (a : ℕ) : mag a ≤ top := by unfold mag; split <;> [assumption; exact Nat.zero_le _]
theorem ex_word {a : ℕ} (h : a < 2 ^ 32) : ∃ s, f32.ex false a = coded s (a % 2 ^ 31) := by
  by_cases h1 : a < 2 ^ 31
  · exact ⟨false, ex_coded (Nat.mod_lt _ (by decide)) (by simp only [Bool.false_eq_true, ite_false]; omega)⟩
  · exact ⟨true, ex_coded (Nat.mod_lt _ (by decide)) (by simp only [ite_true]; omega)⟩
/-- What the instruction makes of a number: its magnitude's code, or a NaN from a NaN. -/
theorem magnitude {a b : ℕ} (ha : a < 2 ^ 32) (h : Magnitude a b) : (a % 2 ^ 31 ≤ top ∧ b = mag a) ∨ (mag a = 0 ∧ b < 2 ^ 32 ∧ f32.ex false b = .nan false) := by
  obtain ⟨s, hs⟩ := ex_word ha
  have ev : ∀ e, coded false (a % 2 ^ 31) = e → (Arith.abs).eval .rn ([a].map (f32.ex false)) = e := fun e he => by
    rw [← he]; simp only [List.map_cons, List.map_nil, Arith.eval, hs]; unfold coded; split_ifs <;> rfl
  by_cases h1 : a % 2 ^ 31 ≤ top
  · refine .inl ⟨h1, ?_⟩
    rw [mag, ite_eq_left h1]
    exact (AluOp.gives_flt_some (by rw [ite_eq_right (by simp), ev _ rfl]; exact coded_round h1)).1 h
  · refine .inr ⟨by rw [mag, ite_eq_right h1], ?_⟩
    have h2 := (AluOp.gives_flt_none (by rw [ite_eq_right (by simp), ev _ rfl, coded, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl)).1 h
    have h2 : b < 2 ^ 32 ∧ (f32.model b).isNaN = true := h2
    exact ⟨h2.1, by unfold Fmt.ex Fmt.decode; simp [h2.2]⟩
/-- The larger of a number and a magnitude. -/
theorem larger_mag {a b m v : ℕ} (hm : m ≤ top) (ha : a < 2 ^ 32) (h : Magnitude a b) : Larger m b v ↔ v = max m (mag a) := by
  rcases magnitude ha h with ⟨-, rfl⟩ | ⟨h1, -, h2⟩
  · have := mag_le a
    rw [larger_iff hm (.inl (this.trans_lt (by decide))), ite_eq_left this]
  · rw [larger_iff hm (.inr h2), h1, max_eq_left (Nat.zero_le m)]
    split
    · next le => rw [ex_code (le.trans_lt (by decide)), coded] at h2; split_ifs at h2; omega
    · rfl
/-- A magnitude against the zero from which the search starts. -/
theorem first_mag {a b v : ℕ} (ha : a < 2 ^ 32) (h : Magnitude a b) (h' : Larger b 0 v) : v = mag a := by
  rcases magnitude ha h with ⟨-, rfl⟩ | ⟨h1, -, h2⟩
  · rw [larger_iff (mag_le a) (.inl (by decide)), ite_eq_left (by decide), max_eq_left (Nat.zero_le _)] at h'; exact h'
  · rw [h1]
    refine (AluOp.gives_flt_some (r := 0) ?_).1 h'
    simp only [List.map_cons, List.map_nil, Arith.eval, List.foldl_cons, List.foldl_nil, h2]
    decide +kernel
/-- **The largest of some magnitudes is the largest code**, in whatever order they are met. -/
theorem largest_of : ∀ {as : List ℕ}, (∀ a ∈ as, a < 2 ^ 32) → Largest as ((as.map mag).foldr max 0) ∧ (as.map mag).foldr max 0 ≤ top
  | [], _ => ⟨.nil, Nat.zero_le _⟩
  | a :: as, h => by
    obtain ⟨h1, h2⟩ := largest_of (as := as) fun b hb => h b (.tail _ hb)
    obtain ⟨b, hb⟩ := AluOp.exists_gives_f32 .abs .rn false false [a]
    refine ⟨.cons h1 hb ((larger_mag h2 (h a (.head _)) hb).2 ?_), ?_⟩
    · rw [List.map_cons, List.foldr_cons, max_comm]
    · rw [List.map_cons, List.foldr_cons]; exact max_le (mag_le a) h2
end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.largest_of
#print axioms Lachesis.MegaMoe.Num.first_mag
