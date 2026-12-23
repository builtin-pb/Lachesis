import Proofs.Snapshot.Sampling.Float
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The kernel's sums over the reals: one float each, monotone, and one rounding from the exact sum -/
namespace Targets.FiTopkToppSampling
open Lachesis Lachesis.Float

set_option maxRecDepth 4096

variable {x y z a b a' b' v w n m : Nat} {q p : ℤ} {ftz : Bool}

/-- The word a computation gives, from what its exact result rounds to. -/
theorem gives_iff {o : Arith} {xs : List Nat} {e : Ex} (he : o.eval .rn (xs.map (f32.ex ftz)) = e) (hv : f32.round .rn ftz false e = some v) :
    (AluOp.flt o f32 1 .rn ftz false).gives xs w = true ↔ w = v :=
  AluOp.gives_flt_some (by simpa only [Bool.false_eq_true, ↓reduceIte, he] using hv)

/-- A positive float in range is zero or no less than the least normal one. -/
theorem real_split (hx : Pos x) (fin : x < 0x7F800000) : real x = 0 ∨ 1 / 2 ^ 126 ≤ real x :=
  hx.imp (by rintro rfl; exact real_zero) fun h => real_ge h.1 fin

/-- So is the sum of two. -/
theorem sum_split (hx : Pos x) (hy : Pos y) (fx : x < 0x7F800000) (fy : y < 0x7F800000) : real x + real y = 0 ∨ 1 / 2 ^ 126 ≤ real x + real y := by
  have := real_nonneg fx
  have := real_nonneg fy
  rcases real_split hx fx with h | h <;> rcases real_split hy fy with h' | h' <;> first | (left; linarith) | (right; linarith)

/-- A number that a positive float names rounds to it. -/
theorem round_exact (hz : Pos z) (fz : z < 0x7F800000) (e : (n : ℝ) * 2 ^ q = real z) (ftz : Bool) : f32.round .rn ftz false (.num false n 1 q) = some z := by
  obtain ⟨m, p, -, e', r⟩ := real_num hz fz
  obtain ⟨v, h, -, same⟩ := round_pos n q
  have same := same (by rw [e]; exact real_split hz fz)
  obtain rfl : v = z := (round_le (by rw [e, e']) same r).antisymm (round_le (by rw [e, e']) r same)
  cases ftz <;> assumption

/-! ## Sums -/

theorem add_num (n m : Nat) (q p : ℤ) : ∃ k : Nat, ∃ e : ℤ,
    (Ex.num false n 1 q).add .rn (.num false m 1 p) = .num false k 1 e ∧ (k : ℝ) * 2 ^ e = (n : ℝ) * 2 ^ q + (m : ℝ) * 2 ^ p := by
  refine ⟨n * 2 ^ (q - min q p).toNat + m * 2 ^ (p - min q p).toNat, min q p, ?_, ?_⟩
  · simp only [Ex.add, Ex.over, Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, ← Int.natCast_add, Int.natAbs_natCast,
      beq_self_eq_true]
    congr 1
    split_ifs
    · rfl
    · exact decide_eq_false (by omega)
  · push_cast
    rw [add_mul, mul_assoc, mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero,
      show ((q - min q p).toNat : ℤ) + min q p = q by omega, show ((p - min q p).toNat : ℤ) + min q p = p by omega]

/-- **The sum of two positive floats** is one positive float, flushed or not: what the sum of their numbers rounds to, or `+∞` with either. -/
theorem add_val (hx : Pos x) (hy : Pos y) : ∃ v, (∀ ftz w, (AluOp.flt .add f32 1 .rn ftz false).gives [x, y] w = true ↔ w = v) ∧ Pos v ∧
    (x < 0x7F800000 ∧ y < 0x7F800000 → ∃ (k : Nat) (e : ℤ), (k : ℝ) * 2 ^ e = real x + real y ∧ f32.round .rn false false (.num false k 1 e) = some v) ∧
    (¬(x < 0x7F800000 ∧ y < 0x7F800000) → v = 0x7F800000) := by
  by_cases fin : x < 0x7F800000 ∧ y < 0x7F800000
  · obtain ⟨n, q, h, e, -⟩ := real_num hx fin.1
    obtain ⟨m, p, h', e', -⟩ := real_num hy fin.2
    obtain ⟨k, i, hk, sum⟩ := add_num n m q p
    obtain ⟨v, r, pv, same⟩ := round_pos k i
    have same := same (by rw [sum, e, e']; exact sum_split hx hy fin.1 fin.2)
    exact ⟨v, fun ftz w => gives_iff (e := .num false k 1 i) (by simp only [List.map_cons, List.map_nil, Arith.eval, h, h', hk]) (by cases ftz <;> assumption), pv,
      fun _ => ⟨k, i, by rw [sum, e, e'], same⟩, fun h => absurd fin h⟩
  · refine ⟨0x7F800000, fun ftz w => gives_iff (e := .inf false) ?_ (by cases ftz <;> rfl), .inr (by omega), fun h => absurd h fin, fun _ => rfl⟩
    simp only [List.map_cons, List.map_nil, Arith.eval]
    rcases hx.le.eq_or_lt with rfl | fx <;> rcases hy.le.eq_or_lt with rfl | fy
    · rw [ex_inf]; rfl
    · obtain ⟨n, q, h, -⟩ := real_num hy fy; rw [ex_inf, h]; rfl
    · obtain ⟨n, q, h, -⟩ := real_num hx fx; rw [ex_inf, h]; rfl
    · exact absurd ⟨fx, fy⟩ fin

open Classical in
/-- The number the kernel's addition gives for two positive floats. -/
noncomputable def fadd (x y : Nat) : Nat := if h : Pos x ∧ Pos y then (add_val h.1 h.2).choose else 0

theorem fadd_iff (hx : Pos x) (hy : Pos y) (ftz : Bool) : (AluOp.flt .add f32 1 .rn ftz false).gives [x, y] w = true ↔ w = fadd x y := by
  rw [fadd, dite_eq_left ⟨hx, hy⟩]; exact (add_val hx hy).choose_spec.1 ftz w

theorem fadd_pos (x y : Nat) : Pos (fadd x y) := by
  unfold fadd; split
  · next h => exact (add_val h.1 h.2).choose_spec.2.1
  · exact .zero

theorem fadd_num (hx : Pos x) (hy : Pos y) (fx : x < 0x7F800000) (fy : y < 0x7F800000) :
    ∃ (k : Nat) (e : ℤ), (k : ℝ) * 2 ^ e = real x + real y ∧ f32.round .rn false false (.num false k 1 e) = some (fadd x y) := by
  rw [fadd, dite_eq_left ⟨hx, hy⟩]; exact (add_val hx hy).choose_spec.2.2.1 ⟨fx, fy⟩

theorem fadd_inf (hx : Pos x) (hy : Pos y) (h : ¬(x < 0x7F800000 ∧ y < 0x7F800000)) : fadd x y = 0x7F800000 := by
  rw [fadd, dite_eq_left ⟨hx, hy⟩]; exact (add_val hx hy).choose_spec.2.2.2 h

/-- **The sum is monotone** in the operands' numbers. -/
theorem fadd_le (hx : Pos a) (hy : Pos b) (hx' : Pos a') (hy' : Pos b') (fa : a < 0x7F800000) (fb : b < 0x7F800000)
    (h : a' < 0x7F800000 → b' < 0x7F800000 → real a + real b ≤ real a' + real b') : fadd a b ≤ fadd a' b' := by
  by_cases fin : a' < 0x7F800000 ∧ b' < 0x7F800000
  · obtain ⟨n, q, e, r⟩ := fadd_num hx hy fa fb
    obtain ⟨m, p, e', r'⟩ := fadd_num hx' hy' fin.1 fin.2
    exact round_le (by rw [e, e']; exact h fin.1 fin.2) r r'
  · rw [fadd_inf hx' hy' fin]; exact (fadd_pos ..).le

theorem fadd_mono (hx : Pos a) (hy : Pos b) (hx' : Pos a') (hy' : Pos b') (h : a ≤ a') (h' : b ≤ b') : fadd a b ≤ fadd a' b' := by
  by_cases fin : a < 0x7F800000 ∧ b < 0x7F800000
  · exact fadd_le hx hy hx' hy' fin.1 fin.2 fun fa' fb' => add_le_add ((real_le hx hx' fin.1 fa').mpr h) ((real_le hy hy' fin.2 fb').mpr h')
  · have := hx'.le; have := hy'.le
    rw [fadd_inf hx' hy' (by omega)]; exact (fadd_pos ..).le

theorem fadd_comm (hx : Pos x) (hy : Pos y) : fadd x y = fadd y x := by
  by_cases fin : x < 0x7F800000 ∧ y < 0x7F800000
  · exact (fadd_le hx hy hy hx fin.1 fin.2 fun _ _ => (add_comm ..).le).antisymm (fadd_le hy hx hx hy fin.2 fin.1 fun _ _ => (add_comm ..).le)
  · rw [fadd_inf hx hy fin, fadd_inf hy hx (by omega)]

theorem fadd_zero (hx : Pos x) : fadd x 0 = x := by
  rcases hx.le.eq_or_lt with rfl | fx
  · exact fadd_inf hx .zero (by omega)
  · obtain ⟨n, q, e, r⟩ := fadd_num hx .zero fx (by omega)
    exact Option.some.inj (r.symm.trans (round_exact hx fx (by rw [e, real_zero, add_zero]) _))

theorem add_zero' (hx : Pos x) (h : (AluOp.flt .add f32 1 .rn ftz false).gives [x, 0] v = true) : v = x :=
  ((fadd_iff hx .zero ftz).mp h).trans (fadd_zero hx)

theorem zero_add' (hx : Pos x) (h : (AluOp.flt .add f32 1 .rn ftz false).gives [0, x] v = true) : v = x :=
  ((fadd_iff .zero hx ftz).mp h).trans ((fadd_comm .zero hx).trans (fadd_zero hx))

/-- **One addition is one rounding**, and does not overflow short of `2 ^ 120`. -/
theorem fadd_off (hx : Pos x) (hy : Pos y) (fx : x < 0x7F800000) (fy : y < 0x7F800000) (small : real x + real y ≤ 2 ^ 120) :
    fadd x y < 0x7F800000 ∧ Off 1 (real (fadd x y)) (real x + real y) := by
  obtain ⟨k, e, sum, r⟩ := fadd_num hx hy fx fy
  rw [← sum] at small ⊢
  refine (round_near small r).imp_right fun h => h.resolve_left fun h => ?_
  rw [sum] at h
  rcases sum_split hx hy fx fy with h | h <;> linarith

/-- Halving a float past twice the least normal one lowers its exponent, flushed or not; an infinity stays. -/
theorem half_val (hx : Pos x) (h : 2 ^ 24 ≤ x) :
    (AluOp.flt .mul f32 1 .rn ftz false).gives [x, 0x3F000000] w = true ↔ w = if x = 0x7F800000 then x else x - 2 ^ 23 := by
  have hc := ex_normal (w := 0x3F000000) (by omega) (by omega) ftz
  rcases hx.le.eq_or_lt with rfl | fx
  · exact gives_iff (e := .inf false) (by simp only [List.map_cons, List.map_nil, Arith.eval, ex_inf, hc]; rfl) (by cases ftz <;> rfl)
  obtain ⟨n, q, hn, e, -⟩ := real_num hx fx
  have double := real_double (w := x - 2 ^ 23) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega), ← e] at double
  rw [ite_eq_right fx.ne]
  refine gives_iff (e := .num false (n * 2 ^ 23) 1 (q + -24)) (by simp only [List.map_cons, List.map_nil, Arith.eval, hn, hc]; rfl)
    (round_exact (.inr (by omega)) (by omega) ?_ _)
  generalize real (x - 2 ^ 23) = r at *
  rw [zpow_add₀ two_ne_zero]; push_cast; norm_num; linarith

/-! ## Counting roundings -/

variable {N M : Nat} {r s t : ℝ}

/-- The factor is at least 1. -/
theorem base_one (N : Nat) : 1 ≤ base ^ N := one_le_pow₀ (by norm_num [base])

theorem base_nonneg (N : Nat) : 0 ≤ base ^ N := zero_le_one.trans (base_one N)

/-- One step after another. -/
theorem le_step (h : r ≤ base ^ N * s) (h' : s ≤ base ^ M * t) : r ≤ base ^ (N + M) * t := by
  rw [pow_add, mul_assoc]; exact h.trans (mul_le_mul_of_nonneg_left h' (base_nonneg N))

/-- A bound by fewer roundings is one by more. -/
theorem le_more (h : r ≤ base ^ N * s) (hs : 0 ≤ s) (NM : N ≤ M) : r ≤ base ^ M * s :=
  h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num [base]) NM) hs)

theorem Off.more (h : Off N r s) (hr : 0 ≤ r) (hs : 0 ≤ s) (NM : N ≤ M) : Off M r s := ⟨le_more h.1 hs NM, le_more h.2 hr NM⟩

theorem Off.refl (r : ℝ) (hr : 0 ≤ r) : Off N r r := ⟨le_mul_of_one_le_left hr (base_one N), le_mul_of_one_le_left hr (base_one N)⟩

/-- The roundings add. -/
theorem Off.trans (h : Off N r s) (h' : Off M s t) : Off (N + M) r t := ⟨le_step h.1 h'.1, Nat.add_comm N M ▸ le_step h'.2 h.2⟩

/-- A nonnegative factor keeps them. -/
theorem Off.mul (h : Off N r s) (ht : 0 ≤ t) : Off N (t * r) (t * s) :=
  ⟨by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h.1 ht, by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h.2 ht⟩

/-- So does a sum. -/
theorem Off.add {r' s' : ℝ} (h : Off N r s) (h' : Off N r' s') : Off N (r + r') (s + s') := by
  constructor <;> rw [mul_add] <;> linarith [h.1, h.2, h'.1, h'.2]

/-- Up to `2 ^ 23` roundings come to about their number in units of the last place. -/
theorem base_pow (h : N ≤ 2 ^ 23) : base ^ N ≤ 1 + 8 / 5 * N / 2 ^ 24 := by
  have small : (N : ℝ) ≤ 2 ^ 23 := by exact_mod_cast h
  have e : base ^ N ≤ Real.exp (N * (1025 / 2 ^ 34)) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num [base]) (by unfold base; linarith [Real.add_one_le_exp (1025 / 2 ^ 34 : ℝ)]) N
  have n0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := N * (1025 / 2 ^ 34)) (abs_le.mpr ⟨by linarith, by linarith⟩))).2
  nlinarith

end Targets.FiTopkToppSampling
