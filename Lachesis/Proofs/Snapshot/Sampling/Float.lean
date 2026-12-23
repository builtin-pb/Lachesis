import Proofs.Snapshot.Sampling.Target
import Proofs.Kit.AluTotal
import Proofs.Kit.Value.Exact
import Proofs.Kit.Value.Round.Compare
import Proofs.Kit.Value.Round.Flush

/-!
# The positive floats the sampling kernel computes with

Every number the kernel adds, scales or compares against is `Pos`: zero, a normal positive float or `+∞`. A word names the number `real`,
a subnormal 0. The kernel's comparisons are the order of these numbers, for positive floats that of the bits. Rounding is monotone
(`round_le`), so where a sum lies among the floats is read off the numbers; it errs by one factor `base` at most (`round_near`), and flushes
only what is below the least normal float (`round_pos`).
-/

namespace Targets.FiTopkToppSampling
open Lachesis Lachesis.Float FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 4096

/-- A positive float that is no subnormal and no NaN, by its bits. -/
def Pos (x : Nat) : Prop := x = 0 ∨ 0x00800000 ≤ x ∧ x ≤ 0x7F800000

theorem Pos.zero : Pos 0 := .inl rfl
theorem Pos.le {x : Nat} (h : Pos x) : x ≤ 0x7F800000 := by unfold Pos at h; omega
theorem Pos.lt {x : Nat} (h : Pos x) : x < 2 ^ 32 := by unfold Pos at h; omega

/-- The real number a float names, a subnormal taken as 0. -/
noncomputable def real (w : Nat) : ℝ := ((f32.ex true w).toRat : ℝ)

variable {x y v w n m : Nat} {q p : ℤ} {ftz : Bool}

/-! ## The number a word names -/

/-- A word below `+∞`'s is a number, no NaN. -/
theorem fin_of_lt (h : w < 0x7F800000) : (f32.ex false w).fin = true := by
  obtain ⟨s, -, -, h⟩ := f32_raw (w := w) rfl (by omega); rw [h]; rfl

/-- A normal word's significand has its leading bit, flushed or not. -/
theorem ex_normal (h : 2 ^ 23 ≤ w) (fin : w < 0x7F800000) (ftz : Bool) :
    f32.ex ftz w = .num false (2 ^ 23 + w % 2 ^ 23) 1 (((w / 2 ^ 23 : Nat) : ℤ) - 150) := by
  obtain ⟨s, hs, -, he⟩ := f32_raw (w := w) rfl (by omega)
  cases s with
  | true => have : f32.sign true = 2 ^ 31 := rfl; omega
  | false =>
    rw [show w % 2 ^ 31 = w by omega, ite_eq_right (by omega), max_eq_left (by omega)] at he
    cases ftz
    · exact he
    · have := (f32_flush (fin_of_lt fin)).2
      rw [ite_eq_right (by omega)] at this; rw [this, he]

theorem ex_inf (ftz : Bool) : f32.ex ftz 0x7F800000 = .inf false := by cases ftz <;> decide +kernel

theorem real_normal (h : 2 ^ 23 ≤ w) (fin : w < 0x7F800000) :
    real w = (2 ^ 23 + w % 2 ^ 23 : Nat) * 2 ^ (((w / 2 ^ 23 : Nat) : ℤ) - 150) := by
  rw [real, ex_normal h fin, num_value]; simp

/-- A subnormal counts as 0. -/
theorem real_sub (h : w < 2 ^ 23) : real w = 0 := by
  have := (f32_flush (fin_of_lt (w := w) (by omega))).2
  rw [ite_eq_left (by omega)] at this
  obtain ⟨⟨s, h⟩, -⟩ := this
  rw [real, h, num_value]; simp

theorem real_zero : real 0 = 0 := real_sub (by omega)

theorem real_one : real 0x3F800000 = 1 := by rw [real_normal (by omega) (by omega)]; norm_num

theorem real_least : real (2 ^ 23) = 1 / 2 ^ 126 := by rw [real_normal le_rfl (by omega)]; norm_num

theorem real_twice : real (2 ^ 24) = 2 * (1 / 2 ^ 126) := by rw [real_normal (by omega) (by omega)]; norm_num

theorem real_nonneg (fin : w < 0x7F800000) : 0 ≤ real w := by
  by_cases h : w < 2 ^ 23
  · exact (real_sub h).ge
  · rw [real_normal (by omega) fin]; positivity

/-- One more in the exponent. -/
theorem real_double (h : 2 ^ 23 ≤ w) (fin : w + 2 ^ 23 < 0x7F800000) : real (w + 2 ^ 23) = 2 * real w := by
  rw [real_normal (by omega) fin, real_normal h (by omega), show (w + 2 ^ 23) % 2 ^ 23 = w % 2 ^ 23 by omega,
    show (((w + 2 ^ 23) / 2 ^ 23 : Nat) : ℤ) - 150 = ((w / 2 ^ 23 : Nat) : ℤ) - 150 + 1 by omega, zpow_add_one₀ two_ne_zero]
  ring

/-! ## Rounding -/

/-- What a nonnegative number rounds to. -/
theorem round_num (ftz : Bool) (n : Nat) (q : ℤ) : f32.round .rn ftz false (.num false n 1 q) =
    some (min (if n = 0 then 0 else f32.mag .rn false ftz n 1 q) 0x7F800000) := by
  simp only [Fmt.round, show f32.low = 0 from rfl, pow_zero, mul_one, Option.map_id', Fmt.sign, Bool.false_eq_true,
    ↓reduceIte, zero_add, show f32.maxFin = 0x7F7FFFFF from rfl, show f32.inf false = some 0x7F800000 from rfl]
  generalize (if n = 0 then 0 else f32.mag .rn false ftz n 1 q) = b
  split_ifs with h h' <;> first | (exact absurd h' (by decide)) | (congr 1; omega)

/-- The rounded magnitude is the number's, however it is written. -/
private theorem mag_scale (hn : 0 < n) (q : ℤ) :
    f32.mag .rn false false n 1 q = f32.mag .rn false false (n * 2 ^ q.toNat) (2 ^ (-q).toNat) 0 := by
  have rint : ∀ {n d n' d' c : Nat} {k k' : ℤ}, 0 < d → n' * 2 ^ k'.toNat = n * 2 ^ k.toNat * 2 ^ c → d' * 2 ^ (-k').toNat = d * 2 ^ (-k).toNat * 2 ^ c →
      Mode.rn.rint false n d k = Mode.rn.rint false n' d' k' := by
    intro n d n' d' c k k' hd h h'
    have c0 : 0 < 2 ^ c := by positivity
    simp only [Mode.rint, h, h']
    rw [up_eq _ _ (by positivity), up_eq _ _ (by positivity)]
    simp only [Nat.mul_div_mul_right _ _ c0, Nat.mul_mod_mul_right, ← mul_assoc, Nat.mul_lt_mul_right c0, Nat.mul_left_inj c0.ne']
  have l := Nat.log2_self_le hn.ne'
  have l' : ¬n * 2 ^ q.toNat * 2 ^ (-q).toNat < 2 ^ (-q).toNat * 2 ^ (n.log2 + q.toNat) := by
    rw [not_lt, mul_comm, pow_add]; gcongr
  simp only [Fmt.mag, Nat.log2_mul_two_pow _ _ hn.ne', Nat.log2_two_pow, show (1 : Nat).log2 = 0 from rfl, ite_eq_right l', pow_zero, mul_one, one_mul,
    ite_eq_right l.not_gt, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
  have e : ((n.log2 + q.toNat : Nat) : ℤ) - (-q).toNat - 0 + 0 = n.log2 - (0 : Nat) - 0 + q := by omega
  rw [e]
  generalize max ((n.log2 : ℤ) - (0 : Nat) - 0 + q) _ = L
  rw [rint (n' := n * 2 ^ q.toNat) (d' := 2 ^ (-q).toNat) (k' := 0 - L + f32.fracWidth) one_pos
    (c := q.toNat + (0 - L + f32.fracWidth).toNat - (q - L + f32.fracWidth).toNat)]
  · rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
  · rw [one_mul, ← pow_add, ← pow_add]; congr 1; omega

/-- **Rounding is monotone.** -/
theorem round_le (h : (n : ℝ) * 2 ^ q ≤ m * 2 ^ p) (hv : f32.round .rn false false (.num false n 1 q) = some v)
    (hw : f32.round .rn false false (.num false m 1 p) = some w) : v ≤ w := by
  rw [round_num] at hv hw
  cases hv; cases hw
  refine min_le_min_right _ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  have X : 0 < (n : ℝ) * 2 ^ q := by positivity
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0] at h; simp at h; linarith
  rw [ite_eq_right hn.ne', ite_eq_right hm.ne', mag_scale hn, mag_scale hm]
  have value : ∀ (n : Nat) (q : ℤ), (((n * 2 ^ q.toNat : Nat) : ℚ) / (2 ^ (-q).toNat : Nat)) = n * 2 ^ q := fun n q => by
    conv_rhs => rw [← Int.toNat_sub_toNat_neg q, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
    push_cast; ring
  refine Float.mag_mono _ _ _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity) ?_
  rw [value, value, ← Rat.cast_le (K := ℝ)]; push_cast; exact h

/-- **A positive float below `+∞` as an exact number**, which rounds to it. -/
theorem real_num (hx : Pos x) (fin : x < 0x7F800000) : ∃ n q, (∀ ftz, f32.ex ftz x = .num false n 1 q) ∧ (n : ℝ) * 2 ^ q = real x ∧
    f32.round .rn false false (.num false n 1 q) = some x := by
  obtain ⟨n, q, h, e⟩ : ∃ n q, (∀ ftz, f32.ex ftz x = .num false n 1 q) ∧ (n : ℝ) * 2 ^ q = real x := by
    rcases hx with rfl | h
    · exact ⟨0, -149, fun ftz => by cases ftz <;> rfl, by rw [real_zero]; simp⟩
    · exact ⟨_, _, ex_normal (by omega) fin, (real_normal (by omega) fin).symm⟩
  exact ⟨n, q, h, e, h false ▸ f32_round_ex .rn hx.lt (fin_of_lt fin)⟩

/-! ## Order -/

/-- **The numbers of positive floats are in the order of the bits.** -/
theorem real_le (hx : Pos x) (hy : Pos y) (fx : x < 0x7F800000) (fy : y < 0x7F800000) : real x ≤ real y ↔ x ≤ y := by
  have key : ∀ {x y}, Pos x → Pos y → x < 0x7F800000 → y < 0x7F800000 → real x ≤ real y → x ≤ y := fun hx hy fx fy h => by
    obtain ⟨n, q, -, e, r⟩ := real_num hx fx
    obtain ⟨m, p, -, e', r'⟩ := real_num hy fy
    exact round_le (by rwa [e, e']) r r'
  refine ⟨key hx hy fx fy, fun h => not_lt.mp fun lt => ?_⟩
  obtain rfl := h.antisymm (key hy hx fy fx lt.le)
  exact lt_irrefl _ lt

theorem real_lt (hx : Pos x) (hy : Pos y) (fx : x < 0x7F800000) (fy : y < 0x7F800000) : real x < real y ↔ x < y := by
  rw [← not_le, real_le hy hx fy fx, not_le]

/-- A normal one is no less than the least. -/
theorem real_ge (h : 2 ^ 23 ≤ w) (fin : w < 0x7F800000) : 1 / 2 ^ 126 ≤ real w :=
  real_least ▸ (real_le (.inr (by omega)) (.inr (by omega)) (by omega) fin).mpr h

/-- A word up to 1.0's is a number in `[0, 1]`. -/
theorem unit_real (h : w ≤ 0x3F800000) : 0 ≤ real w ∧ real w ≤ 1 := by
  refine ⟨real_nonneg (by omega), ?_⟩
  by_cases sub : w < 2 ^ 23
  · rw [real_sub sub]; exact zero_le_one
  · exact real_one ▸ (real_le (.inr (by omega)) (.inr (by omega)) (by omega) (by omega)).mpr h

/-- On finite floats of either sign `Less` is the order of the numbers. -/
private theorem less_fin (hv : (f32.ex false v).fin = true) (hw : (f32.ex false w).fin = true) : Less v w = true ↔ real v < real w := by
  have h := f32_cmp (f32_flush_error hv).1 (f32_flush_error hw).1
  rw [(f32_flush hv).1, (f32_flush hw).1] at h
  rw [Less, h, ← compare_lt_iff_lt, real, real]
  generalize compare (_ : ℝ) _ = o; cases o <;> simp [Rel.holds]

/-- **On nonnegative words below `+∞`, `Less` is the order of the numbers.** -/
theorem less_real (hv : v < 0x7F800000) (hw : w < 0x7F800000) : Less v w = true ↔ real v < real w := less_fin (fin_of_lt hv) (fin_of_lt hw)

/-- **On positive floats `Less` is the order of the bits.** -/
theorem less_iff (hx : Pos x) (hy : Pos y) : Less x y = true ↔ x < y := by
  rcases hx.le.eq_or_lt with rfl | fx <;> rcases hy.le.eq_or_lt with rfl | fy
  · simp [Less, ex_inf, Ex.cmp, Rel.holds]
  · obtain ⟨n, q, h, -⟩ := real_num hy fy
    simp [Less, ex_inf, h, Ex.cmp, Rel.holds, fy.le]
  · obtain ⟨n, q, h, -⟩ := real_num hx fx
    simp [Less, ex_inf, h, Ex.cmp, Rel.holds, fx]
  · rw [less_real fx fy, real_lt hx hy fx fy]

/-- **A probability greater than a positive float is one too**, neither 0, subnormal, negative nor a NaN. -/
theorem less_pos {l : Nat} (hl : Pos l) (hx : x < 2 ^ 32) (h : Less l x = true) : Pos x ∧ l < x := by
  suffices hp : Pos x from ⟨hp, (less_iff hl hp).mp h⟩
  rcases hl.le.eq_or_lt with rfl | fl
  · unfold Less at h; rw [ex_inf] at h
    generalize f32.ex true x = e at h
    rcases e with _ | s | _ <;> [cases h; cases s <;> cases h; cases h]
  obtain ⟨n, q, hn, -⟩ := real_num hl fl
  by_cases fx : x % 2 ^ 31 < 255 * 2 ^ 23
  · obtain ⟨s, hs, -, he⟩ := f32_raw (w := x) rfl fx
    have fin : (f32.ex false x).fin = true := by rw [he]; rfl
    have pos : 0 < real x := (real_nonneg fl).trans_lt ((less_fin (fin_of_lt fl) fin).mp h)
    have flush := (f32_flush fin).2
    rw [real] at pos
    split_ifs at flush with low
    · obtain ⟨⟨s, e⟩, -⟩ := flush; rw [e, num_value] at pos; simp at pos
    · rw [flush, he, num_value] at pos
      cases s with
      | false => have : f32.sign false = 0 := rfl; unfold Pos; omega
      | true => exact absurd pos (not_lt.mpr (by simp; positivity))
  -- an infinity or a NaN
  by_contra hp
  unfold Less at h
  rw [hn] at h
  by_cases neg : x = 0xFF800000
  · subst neg; rw [show f32.ex true 0xFF800000 = .inf true by decide +kernel] at h; cases h
  have nan : (f32.model x).isNaN = true := by
    have hv : (f32.model x).toNatBits = x := by change x / 2 ^ 0 % 2 ^ 32 = x; omega
    change ((f32.model x).expField == 255 && (f32.model x).fracField != 0) = true
    rw [Model.expField_eq_internal_apply, Model.fracField_eq_internal_apply, Model.Internal.expField, Model.Internal.fracField, hv,
      Nat.shiftRight_eq_div_pow]
    change ((x / 2 ^ 23 &&& (2 ^ 8 - 1)) == 255 && (x &&& (2 ^ 23 - 1)) != 0) = true
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    unfold Pos at hp
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    omega
  rw [show f32.ex true x = .nan false by simp [Fmt.ex, Fmt.decode, nan]] at h; cases h

/-! ## The kernel's comparisons

`setp.gt`, `setp.leu` and `setp.lt` under `.ftz`, of any operands: a NaN is not greater, and it is "not above". -/

private theorem cmp_swap (x y : Ex) : y.cmp x = (x.cmp y).map Ordering.swap := by
  cases x <;> cases y <;> simp only [Ex.cmp, Option.map_none, Option.map_some, Option.some.injEq]
  · rename_i s t; cases s <;> cases t <;> rfl
  · split <;> rfl
  · split <;> rfl
  · rw [min_comm]; exact Std.OrientedCmp.eq_swap

private theorem holds_gt (x y : Ex) :
    (⟨false, false, true, false⟩ : Rel).holds (x.cmp y) = (⟨true, false, false, false⟩ : Rel).holds (y.cmp x) := by
  rw [cmp_swap x y]; rcases x.cmp y with _ | _ | _ | _ <;> rfl

private theorem holds_leu (x y : Ex) :
    (⟨true, true, false, true⟩ : Rel).holds (x.cmp y) = !(⟨true, false, false, false⟩ : Rel).holds (y.cmp x) := by
  rw [cmp_swap x y]; rcases x.cmp y with _ | _ | _ | _ <;> rfl

theorem setp_gt {x y t n : Nat} :
    (AluOp.fsetp ⟨false, false, true, false⟩ f32 true t).gives [x, y] n = true ↔ n = if Less y x then t else 0 := by
  simp only [AluOp.gives, AluOp.unspec, AluOp.lanes, AluOp.apply, beq_iff_eq, Less]
  rw [holds_gt]
  exact Iff.rfl

theorem setp_leu {x y t n : Nat} :
    (AluOp.fsetp ⟨true, true, false, true⟩ f32 true t).gives [x, y] n = true ↔ n = if Less y x then 0 else t := by
  simp only [AluOp.gives, AluOp.unspec, AluOp.lanes, AluOp.apply, beq_iff_eq, Less]
  rw [holds_leu]
  have h : ∀ b : Bool, (n = if (!b) = true then t else 0) ↔ n = if b = true then 0 else t := by
    intro b; cases b <;> rfl
  exact h _

/-! ## Roundings counted -/

/-- What one rounding to nearest can multiply or divide a number by, at most. -/
noncomputable def base : ℝ := 1 + 1025 / 2 ^ 34

/-- **`x` and `y` are at most `N` roundings apart.** -/
def Off (N : Nat) (x y : ℝ) : Prop := x ≤ base ^ N * y ∧ y ≤ base ^ N * x

/-- Under `.ftz` a number no subnormal rounds as without; one below the least normal rounds in its own place, so to 0 or up to the least
normal, and then its double rounds to twice that. -/
private theorem round_ftz (hn : 0 < n) (q : ℤ) : ∃ v, f32.round .rn true false (.num false n 1 q) = some v ∧
    (1 / 2 ^ 126 ≤ (n : ℝ) * 2 ^ q ∧ 2 ^ 23 ≤ v ∧ f32.round .rn false false (.num false n 1 q) = some v ∨
      (n : ℝ) * 2 ^ q < 1 / 2 ^ 126 ∧ (v = 0 ∨ v = 2 ^ 23 ∧ f32.round .rn false false (.num false n 1 (q + 1)) = some (2 ^ 24))) := by
  have l := Nat.log2_self_le hn.ne'
  have least : (1 : ℝ) / 2 ^ 126 = 2 ^ (-126 : ℤ) := by norm_num
  have bounds : ∀ i : ℤ, (2 : ℝ) ^ ((n.log2 : ℤ) + i) ≤ n * 2 ^ i ∧ (n : ℝ) * 2 ^ i < 2 ^ ((n.log2 : ℤ) + i + 1) := fun i => by
    rw [add_right_comm _ i, zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero (_ + 1), zpow_add_one₀ two_ne_zero, zpow_natCast, ← pow_succ]
    exact ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast l) (by positivity), mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_log2_self) (by positivity)⟩
  obtain ⟨k, hk⟩ : ∃ k : Nat, k = (-126 - ((n.log2 : ℤ) + q)).toNat := ⟨_, rfl⟩
  have e : f32.mag .rn false true n 1 q =
      if f32.mag .rn false false n 1 (q + k) < (k + 1) * 2 ^ 23 then 0 else f32.mag .rn false false n 1 (q + k) - k * 2 ^ 23 := by
    simp only [Fmt.mag, show (1 : Nat).log2 = 0 from rfl, pow_zero, mul_one, one_mul, ite_eq_right l.not_gt, Nat.cast_zero, sub_zero, ↓reduceIte,
      show f32.fracWidth = 23 from rfl, show f32.exponentBias = 127 from rfl, Bool.true_and, Bool.false_and, Bool.false_eq_true, decide_eq_true_eq, Nat.cast_ofNat]
    rw [max_eq_left (by omega), show q + k - ((n.log2 : ℤ) + (q + k)) + 23 = q - ((n.log2 : ℤ) + q) + 23 by ring]
    generalize Mode.rint .rn false n 1 _ = z
    split_ifs <;> omega
  have r := round_num false n (q + k)
  refine ⟨_, round_num true n q, ?_⟩
  rw [ite_eq_right hn.ne'] at r ⊢
  rw [e]
  by_cases h : -126 ≤ (n.log2 : ℤ) + q
  · obtain rfl : k = 0 := by omega
    have large : 1 / 2 ^ 126 ≤ (n : ℝ) * 2 ^ q := least ▸ (zpow_le_zpow_right₀ (by norm_num) h).trans (bounds q).1
    obtain ⟨m, p, -, e', r'⟩ := real_num (x := 2 ^ 23) (.inr (by omega)) (by omega)
    rw [Nat.cast_zero, add_zero] at r ⊢
    have := round_le (by rwa [e', real_least]) r' r
    rw [ite_eq_right (by omega)]
    exact .inl ⟨large, by omega, r⟩
  · obtain ⟨m, p, -, e', r'⟩ := real_num (x := 2 ^ 24) (.inr (by omega)) (by omega)
    have := round_le (by
      rw [e', real_twice, least, ← zpow_one_add₀ two_ne_zero]
      exact ((bounds _).2.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega))).le) r r'
    refine .inr ⟨least ▸ (bounds q).2.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega)), ?_⟩
    split_ifs with low
    · exact .inl rfl
    obtain rfl : k = 1 := by omega
    exact .inr ⟨by omega, r.trans (congrArg some (by omega))⟩

/-- **What a nonnegative number rounds to**, under `.ftz` a positive float, and the same without unless the number is below the least normal. -/
theorem round_pos (n : Nat) (q : ℤ) : ∃ v, f32.round .rn true false (.num false n 1 q) = some v ∧ Pos v ∧
    ((n : ℝ) * 2 ^ q = 0 ∨ 1 / 2 ^ 126 ≤ (n : ℝ) * 2 ^ q → f32.round .rn false false (.num false n 1 q) = some v) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by rw [round_num]; rfl, .zero, fun _ => by rw [round_num]; rfl⟩
  have X : 0 < (n : ℝ) * 2 ^ q := by positivity
  obtain ⟨v, r, h⟩ := round_ftz hn q
  have le := round_num true n q
  rw [r, Option.some.injEq] at le
  exact ⟨v, r, by unfold Pos; omega, fun normal => (h.resolve_right fun h => h.1.not_ge (normal.resolve_left X.ne')).2.2⟩

/-- **It is near the number**, or 0 where the number is below the least normal. -/
theorem round_near (le : (n : ℝ) * 2 ^ q ≤ 2 ^ 120) (h : f32.round .rn ftz false (.num false n 1 q) = some w) :
    w < 0x7F800000 ∧ (real w = 0 ∧ 0 < (n : ℝ) * 2 ^ q ∧ (n : ℝ) * 2 ^ q < 1 / 2 ^ 126 ∨ Off 1 (real w) (n * 2 ^ q)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [round_num, ite_eq_left rfl] at h
    cases h; exact ⟨by omega, .inr (by simp [Off, real_zero])⟩
  have X0 : ∀ q : ℤ, 0 < (n : ℝ) * 2 ^ q := fun q => by positivity
  -- a word no greater than the least normal
  obtain ⟨m, p, hm, e', r⟩ := real_num (x := 2 ^ 23) (.inr (by omega)) (by omega)
  rw [real_least] at e'
  have plain : ∀ {q w}, (n : ℝ) * 2 ^ q ≤ 2 ^ 121 → f32.round .rn false false (.num false n 1 q) = some w →
      w < 0x7F800000 ∧ (real w = 0 ∧ 0 < (n : ℝ) * 2 ^ q ∧ (n : ℝ) * 2 ^ q < 1 / 2 ^ 126 ∨ Off 1 (real w) (n * 2 ^ q)) := fun {q w} le h => by
    have e : ((Ex.num false n 1 q).toRat : ℝ) = n * 2 ^ q := by rw [num_value]; simp
    obtain ⟨w', hw, fin, err, -⟩ := f32_nearest false (n := n) (q := q) one_pos (by rw [e, abs_of_pos (X0 q)]; exact le.trans (by norm_num))
    obtain rfl := Option.some.inj (h.symm.trans hw)
    have lt : w < 0x7F800000 := by
      have := round_num false n q
      rw [h] at this
      refine lt_of_le_of_ne (by cases this; exact min_le_right ..) fun e => ?_
      rw [e, ex_inf] at fin; cases fin
    refine ⟨lt, ?_⟩
    rw [e, abs_of_pos (X0 q)] at err
    by_cases sub : w < 2 ^ 23
    · refine .inl ⟨real_sub sub, X0 q, not_le.mp fun ge => ?_⟩
      have := round_le (by rwa [e']) r h
      omega
    obtain ⟨i, j, hi, eq, -⟩ := real_num (.inr (by omega)) lt
    rw [show ((f32.ex false w).toRat : ℝ) = real w by rw [real, hi, hi]] at err
    have least := real_ge (by omega) lt
    obtain ⟨e1, e2⟩ := abs_le.mp err
    generalize (n : ℝ) * 2 ^ q = X at *
    generalize real w = y at *
    refine .inr ?_
    rcases le_total (X / 2 ^ 24) (1 / 2 ^ 150) with c | c
    · rw [max_eq_right c] at e1 e2; norm_num [Off, base] at *; constructor <;> linarith
    · rw [max_eq_left c] at e1 e2; norm_num [Off, base] at *; constructor <;> linarith
  cases ftz with
  | false => exact plain (le.trans (by norm_num)) h
  | true =>
    obtain ⟨v, hv, same⟩ := round_ftz hn q
    obtain rfl := Option.some.inj (h.symm.trans hv)
    rcases same with ⟨-, -, same⟩ | ⟨tiny, rfl | ⟨rfl, twice⟩⟩
    · exact plain (le.trans (by norm_num)) same
    · exact ⟨by omega, .inl ⟨real_zero, X0 q, tiny⟩⟩
    · have e : (n : ℝ) * 2 ^ (q + 1) = 2 * (n * 2 ^ q) := by rw [zpow_add_one₀ two_ne_zero]; ring
      have off := (plain (by rw [e]; linarith) twice).2.resolve_left fun h => by rw [real_twice] at h; norm_num at h
      rw [real_twice, e] at off
      rw [real_least]
      exact ⟨by omega, .inr ⟨by linarith [off.1], by linarith [off.2]⟩⟩

end Targets.FiTopkToppSampling
