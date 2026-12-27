import Model.Prog
import Tools.ApproxMono
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Approximate results for the search

The model admits an approximate instruction's result by a relation over the reals (`Holds`, `Model/Approx.lean`), and a
step's pick carries the proof (`Pick.approx`), so `Instr.step` stays computable. This untrusted module gives the search
picks with their proofs.

* The checks decide a step with a given result, each proved to imply `Holds`; `approxChoices` proposes the search's
  candidate results through them.
-/

/-!
## Deciding an approximate step with a given result

The model states the bound over `ℝ` (`Holds`). The checker decides a step with a given result by a computable check,
proved to imply `Holds`. This is the direction a witness needs: a yes shows the result is admitted; a no proves nothing.

* **The ulp class** (`ulpCheck`): rationals `lo ≤ y ≤ hi` that round to one value `c`, and the result within `k` steps
  of it.
* **The enclosure** `lo ≤ y ≤ hi` of the exact result `y`: exact where the function is rational (`rcp`, `div`:
  `lo = hi = y`); by squares for `sqrt` and `rsqrt` (`lo² ≤ x ≤ hi²`); by powers for `ex2` without `.ftz`
  (`le_two_rpow`, `two_rpow_le`); by a proved Taylor series for `2^x` (`ex2Encl`) for `ex2`, `lg2` and `tanh`
  (`tanhEncl`). The search proposes `lo` and `hi` without proof; the check verifies them with integer arithmetic.
-/

namespace Lachesis.ApproxCheck

open Lachesis.Float Finset

/-! ### The ulp class -/

/-- `lo` and `hi` round to one value `c` and `r` is a non-NaN value within `k` steps of it. -/
def ulpCheck (f : Fmt) (k : Nat) (lo hi : ℚ) (r : Nat) : Bool :=
  match f.round .rn false false (ofRat lo), f.round .rn false false (ofRat hi) with
  | some c, some c' => c == c' && (f.model r).isNaN == false && decide (|f.ord r - f.ord c| ≤ (k : Int))
  | _, _ => false

theorem ulpCheck_sound {f : Fmt} {k : Nat} {lo hi : ℚ} {r : Nat} {y : ℝ} (hlo : (lo : ℝ) ≤ y) (hhi : y ≤ hi)
    (h : ulpCheck f k lo hi r = true) : (⟨k, 0, 0⟩ : Err).Holds f y r := by
  unfold ulpCheck at h
  split at h
  next c c' h1 h2 =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hn⟩, hk⟩ := h
    exact ⟨hn, y, c, by simp, ⟨lo, hi, hlo, hhi, h1, h2⟩, hk⟩
  next => simp at h

/-! ### Enclosures of `2^x` by powers -/

theorem two_rpow_pow_den (x : ℚ) : ((2 : ℝ) ^ (x : ℝ)) ^ x.den = (2 : ℝ) ^ x.num := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_intCast]
  congr 1
  have hd : (x.den : ℝ) ≠ 0 := by exact_mod_cast x.den_nz
  rw [Rat.cast_def]
  field_simp

theorem le_two_rpow {a : ℚ} (ha : 0 ≤ a) {x : ℚ} (h : a ^ x.den ≤ (2 : ℚ) ^ x.num) : (a : ℝ) ≤ (2 : ℝ) ^ (x : ℝ) := by
  have h2 : ((a ^ x.den : ℚ) : ℝ) ≤ (((2 : ℚ) ^ x.num : ℚ) : ℝ) := Rat.cast_le.2 h
  push_cast at h2
  have h' : (a : ℝ) ^ x.den ≤ ((2 : ℝ) ^ (x : ℝ)) ^ x.den := by rw [two_rpow_pow_den]; exact h2
  exact (pow_le_pow_iff_left₀ (by exact_mod_cast ha) (Real.rpow_nonneg (by norm_num) _) x.den_nz).1 h'

theorem two_rpow_le {b : ℚ} (hb : 0 ≤ b) {x : ℚ} (h : (2 : ℚ) ^ x.num ≤ b ^ x.den) : (2 : ℝ) ^ (x : ℝ) ≤ b := by
  have h2 : (((2 : ℚ) ^ x.num : ℚ) : ℝ) ≤ ((b ^ x.den : ℚ) : ℝ) := Rat.cast_le.2 h
  push_cast at h2
  have h' : ((2 : ℝ) ^ (x : ℝ)) ^ x.den ≤ (b : ℝ) ^ x.den := by rw [two_rpow_pow_den]; exact h2
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by exact_mod_cast hb) x.den_nz).1 h'

/-! ### The checks of `ex2.approx.f32` and `rcp.approx.f32` -/

theorem special_ex2 {e : Ex} (h : e.finNZ = true) : Fn.special .ex2 [e] = none := by
  match e, h with
  | .num _ (_ + 1) _ _, _ => rfl

theorem special_rcp {e : Ex} (h : e.finNZ = true) : Fn.special .rcp [e] = none := by
  simp [Fn.special, h]

/-- `ex2.approx.f32` (no `.ftz`) of bits `x` gives `r`: `x` finite nonzero, `lo ≤ 2^x ≤ hi` shown by powers, and `r`
within 2 steps of their common rounding. -/
def ex2Check (x : Nat) (lo hi : ℚ) (r : Nat) : Bool :=
  let q := (f32.ex false x).toRat
  (f32.ex false x).finNZ && decide (r < 2 ^ 32) && decide (0 ≤ lo) && decide (0 ≤ hi) &&
    decide (lo ^ q.den ≤ (2 : ℚ) ^ q.num) && decide ((2 : ℚ) ^ q.num ≤ hi ^ q.den) && ulpCheck f32 2 lo hi r

theorem ex2Check_sound {x : Nat} {lo hi : ℚ} {r : Nat} (h : ex2Check x lo hi r = true) :
    Holds .ex2 false [x] r := by
  simp only [ex2Check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hf, hr⟩, hlo0⟩, hhi0⟩, hlo⟩, hhi⟩, hu⟩ := h
  refine ⟨hr, ?_⟩
  simp only [List.map_cons, List.map_nil, special_ex2 hf]
  refine ⟨r, by simp [Fmt.flush], fun e he => ?_⟩
  simp only [Fn.bound, Option.some.injEq] at he
  subst he
  exact ulpCheck_sound (le_two_rpow hlo0 hlo) (two_rpow_le hhi0 hhi) hu

/-- `rcp.approx{.ftz}.f32` of bits `x` gives `r`: `x` finite nonzero (after the flush), `r'` within 1 step of `1/x`'s
rounding (the enclosure exact: `lo = hi = 1/x`), and `r` the flush of `r'` (the search proposes `r'`). -/
def rcpCheck (ftz : Bool) (x r' r : Nat) : Bool :=
  let q := (f32.ex ftz x).toRat⁻¹
  (f32.ex ftz x).finNZ && decide (r < 2 ^ 32) && f32.flush ftz r' == r && ulpCheck f32 1 q q r'

theorem rcpCheck_sound {ftz : Bool} {x r' r : Nat} (h : rcpCheck ftz x r' r = true) : Holds .rcp ftz [x] r := by
  simp only [rcpCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hf, hr⟩, hfl⟩, hu⟩ := h
  refine ⟨hr, ?_⟩
  simp only [List.map_cons, List.map_nil, special_rcp hf]
  refine ⟨r', hfl, fun e he => ?_⟩
  simp only [Fn.bound, Option.some.injEq] at he
  subst he
  exact ulpCheck_sound (y := Fn.real .rcp [((f32.ex ftz x).toRat : ℝ)]) (by simp [Fn.real]) (by simp [Fn.real]) hu

/-! ### The relative class, and `sqrt` and `rsqrt` -/

/-- Clamp the proposed word's value to the common relative-error interval. The check verifies its rounding. -/
private def relWitness (f : Fmt) (e lo hi : ℚ) (r : Nat) : ℚ :=
  min (lo + e * lo) (max (hi - e * lo) (f.ex false r).toRat)

/-- Class `err 0 ε` for `y ∈ [lo, hi]`, `0 ≤ lo`, with a rational `e ≤ ε`: the witness rounds to `r`
and lies within `e · lo` of both ends. -/
def relCheck (f : Fmt) (e lo hi : ℚ) (r : Nat) : Bool :=
  let z := relWitness f e lo hi r
  f.round .rn false false (ofRat z) == some r && (f.model r).isNaN == false &&
    decide (0 ≤ lo ∧ 0 ≤ e ∧ z - lo ≤ e * lo ∧ hi - z ≤ e * lo)

theorem relCheck_sound {f : Fmt} {e lo hi : ℚ} {r : Nat} {ε y : ℝ} (hε : (e : ℝ) ≤ ε) (hlo : (lo : ℝ) ≤ y)
    (hhi : y ≤ hi) (h : relCheck f e lo hi r = true) : (⟨0, 0, ε⟩ : Err).Holds f y r := by
  simp only [relCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hround, hn⟩, hlo0, he0, h1, h2⟩ := h
  refine ⟨hn, (relWitness f e lo hi r : ℝ), r, ?_, ⟨_, _, le_refl _, le_refl _, hround, hround⟩, by simp⟩
  have hlo0' : (0 : ℝ) ≤ lo := by exact_mod_cast hlo0
  have hy0 : (0 : ℝ) ≤ y := le_trans hlo0' hlo
  rw [abs_of_nonneg hy0, zero_add, abs_le]
  have h1' : ((relWitness f e lo hi r : ℚ) : ℝ) - lo ≤ e * lo := by exact_mod_cast h1
  have h2' : ((hi : ℚ) : ℝ) - (relWitness f e lo hi r : ℚ) ≤ e * lo := by exact_mod_cast h2
  have hm : (e : ℝ) * lo ≤ ε * y := mul_le_mul hε hlo hlo0' (le_trans (by exact_mod_cast he0) hε)
  constructor <;> linarith

/-- `lo ≤ √x ≤ hi` from `lo² ≤ x ≤ hi²`. -/
theorem sqrt_encl {lo hi : ℚ} {x : ℝ} (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi) (hlo : ((lo ^ 2 : ℚ) : ℝ) ≤ x)
    (hhi : x ≤ ((hi ^ 2 : ℚ) : ℝ)) : (lo : ℝ) ≤ √x ∧ √x ≤ hi := by
  push_cast at hlo hhi
  constructor
  · calc (lo : ℝ) = √((lo : ℝ) ^ 2) := (Real.sqrt_sq (by exact_mod_cast hlo0)).symm
      _ ≤ √x := Real.sqrt_le_sqrt hlo
  · calc √x ≤ √((hi : ℝ) ^ 2) := Real.sqrt_le_sqrt hhi
      _ = hi := Real.sqrt_sq (by exact_mod_cast hhi0)

theorem tp_neg23 : tp (-23) = ((1 / 2 ^ 23 : ℚ) : ℝ) := by
  rw [tp, show (-23 : ℝ) = ((-23 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  norm_num

/-- `sqrt.approx{.ftz}.f32` (S:12878–12880, S:12936–12945). After the input flush, `lo² ≤ x ≤ hi²`;
the relative-error witness rounds to `r'`, which flushes to `r`. -/
def sqrtCheck (ftz : Bool) (x : Nat) (lo hi : ℚ) (r' r : Nat) : Bool :=
  let q := (f32.ex ftz x).toRat
  (f32.ex ftz x).pos && decide (r < 2 ^ 32 ∧ 0 ≤ lo ∧ 0 ≤ hi ∧ lo ^ 2 ≤ q ∧ q ≤ hi ^ 2) &&
    f32.flush ftz r' == r && relCheck f32 (1 / 2 ^ 23) lo hi r'

theorem sqrtCheck_sound {ftz : Bool} {x : Nat} {lo hi : ℚ} {r' r : Nat} (h : sqrtCheck ftz x lo hi r' r = true) :
    Holds .sqrt ftz [x] r := by
  simp only [sqrtCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hp, hr, hlo0, hhi0, hlo, hhi⟩, hfl⟩, hu⟩ := h
  refine ⟨hr, ?_⟩
  simp only [List.map_cons, List.map_nil, Fn.special, hp, ite_true]
  refine ⟨r', hfl, fun e he => ?_⟩
  simp only [Fn.bound, Option.some.injEq] at he
  subst he
  obtain ⟨h1, h2⟩ := sqrt_encl (x := ((f32.ex ftz x).toRat : ℝ)) hlo0 hhi0 (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  exact relCheck_sound tp_neg23.ge h1 h2 hu

/-- `2^-22.9 ≥ e` for `e = 1.07 · 2^-23` (`e^10 ≤ 2^-229`, `le_two_rpow`). -/
def eRsqrt : ℚ := 107 / 100 / 2 ^ 23

theorem tp_neg229 : ((eRsqrt : ℚ) : ℝ) ≤ tp (-22.9) := by
  have h := le_two_rpow (a := eRsqrt) (x := -229 / 10) (by norm_num [eRsqrt]) (by decide +kernel)
  rw [tp, show (-22.9 : ℝ) = (((-229 / 10 : ℚ)) : ℝ) by norm_num]
  exact h

/-- Upper bound for enumerating all words the model may round an `rsqrt` result to. -/
private def rsqrtRelUpper : ℚ := 108 / 100 / 2 ^ 23

theorem tp_neg229_le : tp (-22.9) ≤ (rsqrtRelUpper : ℝ) := by
  rw [tp, show (-22.9 : ℝ) = (((-229 / 10 : ℚ)) : ℝ) by norm_num]
  exact two_rpow_le (by norm_num [rsqrtRelUpper]) (by decide +kernel)

/-- `rsqrt.approx{.ftz}.f32` (S:13026–13038). After the input flush, `lo² ≤ 1/x ≤ hi²`;
the relative-error witness rounds to `r'`, which flushes to `r`. -/
def rsqrtCheck (ftz : Bool) (x : Nat) (lo hi : ℚ) (r' r : Nat) : Bool :=
  let q := (f32.ex ftz x).toRat⁻¹
  (f32.ex ftz x).pos && decide (r < 2 ^ 32 ∧ 0 ≤ lo ∧ 0 ≤ hi ∧ lo ^ 2 ≤ q ∧ q ≤ hi ^ 2) &&
    f32.flush ftz r' == r && relCheck f32 eRsqrt lo hi r'

theorem rsqrtCheck_sound {ftz : Bool} {x : Nat} {lo hi : ℚ} {r' r : Nat} (h : rsqrtCheck ftz x lo hi r' r = true) :
    Holds .rsqrt ftz [x] r := by
  simp only [rsqrtCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hp, hr, hlo0, hhi0, hlo, hhi⟩, hfl⟩, hu⟩ := h
  refine ⟨hr, ?_⟩
  simp only [List.map_cons, List.map_nil, Fn.special, hp, ite_true]
  refine ⟨r', hfl, fun e he => ?_⟩
  simp only [Fn.bound, Option.some.injEq] at he
  subst he
  obtain ⟨h1, h2⟩ := sqrt_encl (x := ((f32.ex ftz x).toRat⁻¹ : ℚ)) hlo0 hhi0 (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  push_cast at h1 h2
  rw [Real.sqrt_inv] at h1 h2
  exact relCheck_sound tp_neg229 h1 h2 hu

/-! ### A proved series enclosure of `2^x` for every finite `x` -/

/-- The Taylor sum of `exp u` in `N` terms, and the bound on its error. -/
def tsum (u : ℚ) (N : Nat) : ℚ := ∑ i ∈ range N, u ^ i / (i.factorial : ℚ)
def terr (u : ℚ) (N : Nat) : ℚ := |u| ^ N * ((N.succ : ℚ) / ((N.factorial : ℚ) * N))

theorem exp_encl {u : ℚ} (hu : |u| ≤ 1) {N : Nat} (hN : 0 < N) :
    ((tsum u N - terr u N : ℚ) : ℝ) ≤ Real.exp u ∧ Real.exp u ≤ ((tsum u N + terr u N : ℚ) : ℝ) := by
  have h := Real.exp_bound (x := (u : ℝ)) (by exact_mod_cast hu) hN
  rw [abs_le] at h
  simp only [tsum, terr]
  push_cast at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- Adjacent multiples of 2⁻⁶⁴ bracketing log 2. A 10⁻¹⁰ error can straddle an f32 rounding
midpoint. Check each endpoint by the same series as the exponentials themselves. -/
def ln2lo : ℚ := 12786308645202655659 / 2 ^ 64
def ln2hi : ℚ := 12786308645202655660 / 2 ^ 64

theorem ln2_encl : (ln2lo : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ ln2hi := by
  constructor
  · apply (Real.le_log_iff_exp_le (by norm_num)).2
    refine (exp_encl (u := ln2lo) (by norm_num [ln2lo]) (N := 20) (by decide)).2.trans ?_
    exact_mod_cast (show tsum ln2lo 20 + terr ln2lo 20 ≤ 2 by decide +kernel)
  · apply (Real.log_le_iff_le_exp (by norm_num)).2
    refine le_trans ?_ (exp_encl (u := ln2hi) (by norm_num [ln2hi]) (N := 20) (by decide)).1
    exact_mod_cast (show 2 ≤ tsum ln2hi 20 - terr ln2hi 20 by decide +kernel)

/-- The enclosure of `2^x`, `N` Taylor terms. -/
def ex2Encl (x : ℚ) (N : Nat) : ℚ × ℚ :=
  let t := Int.fract x
  ((2 : ℚ) ^ ⌊x⌋ * (tsum (t * ln2lo) N - terr (t * ln2lo) N),
   (2 : ℚ) ^ ⌊x⌋ * (tsum (t * ln2hi) N + terr (t * ln2hi) N))

theorem two_rpow_split (x : ℚ) :
    (2 : ℝ) ^ (x : ℝ) = (2 : ℝ) ^ ⌊x⌋ * Real.exp (Real.log 2 * ((Int.fract x : ℚ) : ℝ)) := by
  have hx : (x : ℝ) = ((⌊x⌋ : ℤ) : ℝ) + ((Int.fract x : ℚ) : ℝ) := by
    have h2 := congrArg (fun q : ℚ => (q : ℝ)) (Int.floor_add_fract x)
    simp only [Rat.cast_add, Rat.cast_intCast] at h2
    linarith
  rw [hx, Real.rpow_add (by norm_num), Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]

/-- The enclosure for `2^n · exp (log 2 · t)`, `t ∈ [0, 1)`. -/
theorem encl_core (n : ℤ) (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t < 1) {N : Nat} (hN : 0 < N) :
    (((2 : ℚ) ^ n * (tsum (t * ln2lo) N - terr (t * ln2lo) N) : ℚ) : ℝ) ≤ (2 : ℝ) ^ n * Real.exp (Real.log 2 * t) ∧
    (2 : ℝ) ^ n * Real.exp (Real.log 2 * t) ≤ (((2 : ℚ) ^ n * (tsum (t * ln2hi) N + terr (t * ln2hi) N) : ℚ) : ℝ) := by
  have a0 : (0 : ℚ) ≤ ln2lo := by norm_num [ln2lo]
  have a1' : ln2lo ≤ 1 := by norm_num [ln2lo]
  have b0 : (0 : ℚ) ≤ ln2hi := by norm_num [ln2hi]
  have b1' : ln2hi ≤ 1 := by norm_num [ln2hi]
  have hu1 : |t * ln2lo| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg ht0 a0)]; exact mul_le_one₀ ht1.le a0 a1'
  have hu2 : |t * ln2hi| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg ht0 b0)]; exact mul_le_one₀ ht1.le b0 b1'
  obtain ⟨a1, -⟩ := exp_encl hu1 hN
  obtain ⟨-, b2⟩ := exp_encl hu2 hN
  obtain ⟨l1, l2⟩ := ln2_encl
  have ht0' : (0 : ℝ) ≤ t := by exact_mod_cast ht0
  have m1 : Real.exp ((t * ln2lo : ℚ) : ℝ) ≤ Real.exp (Real.log 2 * t) := by
    apply Real.exp_le_exp.2; rw [Rat.cast_mul]; nlinarith
  have m2 : Real.exp (Real.log 2 * t) ≤ Real.exp ((t * ln2hi : ℚ) : ℝ) := by
    apply Real.exp_le_exp.2; rw [Rat.cast_mul]; nlinarith
  have hp : (0 : ℝ) ≤ (2 : ℝ) ^ n := zpow_nonneg (by norm_num) _
  simp only [Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat]
  exact ⟨mul_le_mul_of_nonneg_left (a1.trans m1) hp, mul_le_mul_of_nonneg_left (m2.trans b2) hp⟩

theorem ex2Encl_sound (x : ℚ) {N : Nat} (hN : 0 < N) :
    ((ex2Encl x N).1 : ℝ) ≤ (2 : ℝ) ^ (x : ℝ) ∧ (2 : ℝ) ^ (x : ℝ) ≤ ((ex2Encl x N).2 : ℝ) := by
  rw [two_rpow_split]
  exact encl_core _ _ (Int.fract_nonneg x) (Int.fract_lt_one x) hN

/-- Endpoints for checking the rounding of exp2. Avoid building an integer or denominator with
10³⁰ bits for a softmax centre. In the upper tail the second endpoint stands for any rational at
least 2^128, all of which round to infinity (`round_high`). -/
private def ex2Ends (x : ℚ) : ℚ × ℚ :=
  if x ≤ -151 then (0, (2 : ℚ) ^ (-151 : ℤ))
  else if 128 ≤ x then (2^128, 2^128)
  else ex2Encl x 20

private theorem round_high (q : ℚ) (h : 2^128 ≤ q) :
    f32.round .rn false false (ofRat q) = some 0x7f800000 := by
  have hq : 0 ≤ q := le_trans (by norm_num : (0 : ℚ) ≤ 2^128) h
  have m := magq_mono (2^128) q false false (by rwa [abs_of_nonneg hq, abs_of_pos (by norm_num : (0 : ℚ) < 2^128)])
  have large : ¬ (if q.num.natAbs = 0 then 0 else f32.mag .rn false false q.num.natAbs q.den 0) ≤ f32.maxFin :=
    not_le_of_gt (lt_of_lt_of_le (by decide +kernel) m)
  simp only [ofRat, Fmt.round, not_lt.mpr hq, decide_false, large, ↓reduceIte]
  rfl

private theorem ex2Ends_sound (x : ℚ) {r : Nat} (h : ulpCheck f32 2 (ex2Ends x).1 (ex2Ends x).2 r = true) :
    (⟨2, 0, 0⟩ : Err).Holds f32 ((2 : ℝ) ^ (x : ℝ)) r := by
  unfold ex2Ends at h
  split at h
  next lo =>
    refine ulpCheck_sound (lo := 0) (hi := (2 : ℚ) ^ (-151 : ℤ)) ?_ ?_ h
    · rw [Rat.cast_zero]; positivity
    rw [Rat.cast_zpow, Rat.cast_ofNat, ← Real.rpow_intCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact_mod_cast lo
  split at h
  next hi =>
    have low : (((2 : ℚ)^128 : ℚ) : ℝ) ≤ (2 : ℝ) ^ (x : ℝ) := by
      rw [Rat.cast_pow, Rat.cast_ofNat, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact_mod_cast hi
    obtain ⟨q, hq⟩ := exists_rat_gt ((2 : ℝ) ^ (x : ℝ))
    refine ulpCheck_sound low hq.le ?_
    have hq' : (2 : ℚ)^128 ≤ q := Rat.cast_le.mp (low.trans hq.le)
    change ulpCheck f32 2 (2^128) (2^128) r = true at h
    unfold ulpCheck at h ⊢
    rw [round_high q hq', ← round_high (2^128) le_rfl]
    exact h
  obtain ⟨a, b⟩ := ex2Encl_sound x (N := 20) (by norm_num)
  exact ulpCheck_sound a b h

/-- Check the common rounding, the two-step error window and the optional flush. -/
def ex2SeriesCheck (ftz : Bool) (x r' r : Nat) : Bool :=
  let e := ex2Ends (f32.ex ftz x).toRat
  (f32.ex ftz x).finNZ && decide (r < 2 ^ 32) && f32.flush ftz r' == r && ulpCheck f32 2 e.1 e.2 r'

theorem ex2SeriesCheck_sound {ftz : Bool} {x r' r : Nat} (h : ex2SeriesCheck ftz x r' r = true) :
    Holds .ex2 ftz [x] r := by
  simp only [ex2SeriesCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hf, hr⟩, hfl⟩, hu⟩ := h
  refine ⟨hr, ?_⟩
  simp only [List.map_cons, List.map_nil, special_ex2 hf]
  refine ⟨r', hfl, fun e he => ?_⟩
  simp only [Fn.bound, Option.some.injEq] at he
  subst he
  exact ex2Ends_sound _ hu

/-! ### `lg2` through the same enclosure, and `div.full` exactly -/

theorem special_lg2 {e : Ex} (h : e.pos = true) : Fn.special .lg2 [e] = none := by
  match e, h with
  | .num false (_ + 1) _ _, _ => rfl

/-- `|z − y| ≤ d` for `y ∈ [lo, hi]` from both ends. -/
theorem abs_sub_of_ends {z y lo hi d : ℝ} (hlo : lo ≤ y) (hhi : y ≤ hi) (h1 : z - lo ≤ d) (h2 : hi - z ≤ d) :
    |z - y| ≤ d := by
  rw [abs_le]; constructor <;> linarith

theorem tp_neg22 : tp (-22) = ((1 / 2 ^ 22 : ℚ) : ℝ) := by
  rw [tp, show (-22 : ℝ) = ((-22 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  norm_num

/-- The least magnitude on `[lo, hi]`. -/
def minAbs (lo hi : ℚ) : ℚ := if 0 ≤ lo then lo else if hi ≤ 0 then -hi else 0

theorem minAbs_le {lo hi : ℚ} {y : ℝ} (hlo : (lo : ℝ) ≤ y) (hhi : y ≤ hi) : ((minAbs lo hi : ℚ) : ℝ) ≤ |y| := by
  unfold minAbs
  split_ifs with h1 h2
  · have : (0 : ℝ) ≤ lo := by exact_mod_cast h1
    rw [abs_of_nonneg (by linarith)]; exact hlo
  · have : (hi : ℝ) ≤ 0 := by exact_mod_cast h2
    rw [abs_of_nonpos (by linarith)]; push_cast; linarith
  · push_cast; exact abs_nonneg y

/-- `|z − y| ≤ e · |y|` for `y ∈ [lo, hi]`, from `z` within `e` times the least magnitude on `[lo, hi]` of both ends. -/
theorem abs_sub_le_rel {z lo hi e : ℚ} {y : ℝ} (he : 0 ≤ e) (hlo : (lo : ℝ) ≤ y) (hhi : y ≤ hi)
    (h1 : z - lo ≤ e * minAbs lo hi) (h2 : hi - z ≤ e * minAbs lo hi) : |(z : ℝ) - y| ≤ (e : ℝ) * |y| := by
  have h1' : (z : ℝ) - lo ≤ ((e * minAbs lo hi : ℚ) : ℝ) := by exact_mod_cast h1
  have h2' : (hi : ℝ) - z ≤ ((e * minAbs lo hi : ℚ) : ℝ) := by exact_mod_cast h2
  refine (abs_sub_of_ends hlo hhi h1' h2').trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_left (minAbs_le hlo hhi) (by exact_mod_cast he)

/-- `lg2.approx{.ftz}.f32` of bits `x` gives `r`: `x` finite positive (after the flush); `2^lo ≤ x ≤ 2^hi` by the series
enclosures, so `lo ≤ log2 x ≤ hi`; `r'`, which rounds to itself and is flushed to `r`, within `2^-22` of both ends on
(0.5, 2), else within `2^-22` of the least magnitude between them. -/
def lg2Check (ftz : Bool) (x : Nat) (lo hi : ℚ) (r' r : Nat) : Bool :=
  let q := (f32.ex ftz x).toRat
  let z := (f32.ex false r').toRat
  let d : ℚ := if 1 / 2 < q ∧ q < 2 then 1 / 2 ^ 22 else 1 / 2 ^ 22 * minAbs lo hi
  (f32.ex ftz x).pos && decide (r < 2 ^ 32) && f32.flush ftz r' == r &&
    f32.round .rn false false (ofRat z) == some r' && (f32.model r').isNaN == false &&
    decide (0 < q ∧ (ex2Encl lo 14).2 ≤ q ∧ q ≤ (ex2Encl hi 14).1 ∧ z - lo ≤ d ∧ hi - z ≤ d)

theorem lg2Check_sound {ftz : Bool} {x : Nat} {lo hi : ℚ} {r' r : Nat} (h : lg2Check ftz x lo hi r' r = true) :
    Holds .lg2 ftz [x] r := by
  simp only [lg2Check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hp, hr⟩, hfl⟩, hround⟩, hn⟩, hq0, hq1, hq2, h1, h2⟩ := h
  refine ⟨hr, ?_⟩
  simp only [List.map_cons, List.map_nil, special_lg2 hp]
  set q := (f32.ex ftz x).toRat with hqdef
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have e1 : (lo : ℝ) ≤ Real.logb 2 q := by
    apply (Real.le_logb_iff_rpow_le (by norm_num) hqr).2
    exact (ex2Encl_sound lo (N := 14) (by norm_num)).2.trans (by exact_mod_cast hq1)
  have e2 : Real.logb 2 q ≤ hi := by
    apply (Real.logb_le_iff_le_rpow (by norm_num) hqr).2
    exact (show (q : ℝ) ≤ ((ex2Encl hi 14).1 : ℝ) by exact_mod_cast hq2).trans (ex2Encl_sound hi (N := 14) (by norm_num)).1
  refine ⟨r', hfl, fun e he => ?_⟩
  refine ⟨hn, ((f32.ex false r').toRat : ℝ), r', ?_, ⟨_, _, le_refl _, le_refl _, hround, hround⟩, by simp⟩
  simp only [Fn.real]
  simp only [Fn.bound] at he
  rw [← hqdef] at he
  split_ifs at he h1 h2 with hc
  · cases he
    rw [tp_neg22]; simp only [zero_mul, add_zero]
    exact abs_sub_of_ends e1 e2 (by exact_mod_cast h1) (by exact_mod_cast h2)
  · cases he
    rw [tp_neg22, zero_add]
    exact abs_sub_le_rel (by norm_num) e1 e2 h1 h2

/-! ### `tanh` through the same enclosure -/

theorem special_tanh {e : Ex} (h : e.finNZ = true) : Fn.special .tanh [e] = none := by
  match e, h with
  | .num _ (_ + 1) _ _, _ => rfl

/-- `tanh x = 1 − 2 / (e^{2x} + 1)`, increasing with `e^{2x}`. -/
theorem tanh_eq_exp (x : ℝ) : Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  have h2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add]; ring_nf
  have hp := Real.exp_pos x
  rw [Real.tanh_eq, h2, Real.exp_neg]
  field_simp
  ring

theorem tp_neg11 : tp (-11) = ((1 / 2 ^ 11 : ℚ) : ℝ) := by
  rw [tp, show (-11 : ℝ) = ((-11 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  norm_num

/-- The ends of `tanh q` from exponents `a ≤ 2|q| / log 2 ≤ b` (`tanhExps`): `tanh |q| = 1 − 2/(e^{2|q|} + 1)` with
`e^{2|q|}` between `2^a` and `2^b` (`ex2Encl`; a nonnegative exponent, so the series keeps `tanh`'s precision near 0),
the upper end 1 (`tanh < 1`) for `b` past 64 so the powers stay small; `tanh` is odd. -/
def tanhEncl (q a b : ℚ) : ℚ × ℚ :=
  let lo := 1 - 2 / ((ex2Encl a 14).1 + 1)
  let hi := if 64 < b then 1 else 1 - 2 / ((ex2Encl b 14).2 + 1)
  if q < 0 then (-hi, -lo) else (lo, hi)

/-- `0 ≤ a`, `a · log 2 ≤ 2|q|` by the upper end of `log 2`'s bracket, `2^a`'s lower end nonnegative, and `b` past 64
or `2|q| ≤ b · log 2` by the lower end. -/
def tanhExps (q a b : ℚ) : Bool :=
  decide (0 ≤ a ∧ a * ln2hi ≤ 2 * |q| ∧ 0 ≤ (ex2Encl a 14).1 ∧ (64 < b ∨ 2 * |q| ≤ b * ln2lo))

theorem tanhEncl_sound {q a b : ℚ} (h : tanhExps q a b = true) :
    ((tanhEncl q a b).1 : ℝ) ≤ Real.tanh q ∧ Real.tanh q ≤ (tanhEncl q a b).2 := by
  simp only [tanhExps, decide_eq_true_eq] at h
  obtain ⟨ha0, ha, hA0, hb⟩ := h
  obtain ⟨l1, l2⟩ := ln2_encl
  have hl0 : (0 : ℝ) < ln2lo := by norm_num [ln2lo]
  have hp0 : (0 : ℝ) ≤ ((|q| : ℚ) : ℝ) := by exact_mod_cast abs_nonneg q
  have hE := Real.exp_pos (2 * ((|q| : ℚ) : ℝ))
  have hlo : ((1 - 2 / ((ex2Encl a 14).1 + 1) : ℚ) : ℝ) ≤ Real.tanh (|q| : ℚ) := by
    have hA : ((ex2Encl a 14).1 : ℝ) ≤ Real.exp (2 * ((|q| : ℚ) : ℝ)) := by
      refine (ex2Encl_sound a (N := 14) (by norm_num)).1.trans ?_
      rw [Real.rpow_def_of_pos (by norm_num)]
      apply Real.exp_le_exp.2
      have h1 : (a : ℝ) * ln2hi ≤ 2 * ((|q| : ℚ) : ℝ) := by exact_mod_cast ha
      have h0 : (0 : ℝ) ≤ a := by exact_mod_cast ha0
      nlinarith
    have hA0' : (0 : ℝ) ≤ (ex2Encl a 14).1 := by exact_mod_cast hA0
    have hd := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 2 by norm_num)
      (show (0 : ℝ) < (ex2Encl a 14).1 + 1 by linarith)
      (show ((ex2Encl a 14).1 : ℝ) + 1 ≤ Real.exp (2 * ((|q| : ℚ) : ℝ)) + 1 by linarith)
    rw [tanh_eq_exp]
    push_cast at hd ⊢
    linarith
  have hhi : Real.tanh (|q| : ℚ) ≤ ((if 64 < b then 1 else 1 - 2 / ((ex2Encl b 14).2 + 1) : ℚ) : ℝ) := by
    split_ifs with hfar
    · push_cast; exact (Real.tanh_lt_one _).le
    · have h1 : (2 : ℝ) * ((|q| : ℚ) : ℝ) ≤ b * ln2lo := by exact_mod_cast hb.resolve_left hfar
      have hB : Real.exp (2 * ((|q| : ℚ) : ℝ)) ≤ ((ex2Encl b 14).2 : ℝ) := by
        refine le_trans ?_ (ex2Encl_sound b (N := 14) (by norm_num)).2
        rw [Real.rpow_def_of_pos (by norm_num)]
        apply Real.exp_le_exp.2
        have hb0 : (0 : ℝ) ≤ b := by nlinarith
        nlinarith
      have hd := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 2 by norm_num)
        (show (0 : ℝ) < Real.exp (2 * ((|q| : ℚ) : ℝ)) + 1 by linarith)
        (show Real.exp (2 * ((|q| : ℚ) : ℝ)) + 1 ≤ ((ex2Encl b 14).2 : ℝ) + 1 by linarith)
      rw [tanh_eq_exp]
      push_cast at hd ⊢
      linarith
  by_cases hq : q < 0
  · simp only [tanhEncl, hq, ↓reduceIte]
    rw [abs_of_neg hq, Rat.cast_neg, Real.tanh_neg] at hlo hhi
    push_cast at hlo hhi ⊢
    constructor <;> linarith
  · simp only [tanhEncl, hq, ↓reduceIte]
    rw [abs_of_nonneg (not_lt.1 hq)] at hlo hhi
    exact ⟨hlo, hhi⟩

/-- `tanh.approx.f32` of bits `x` gives `r`: `x` finite nonzero (after the flush); `tanh x` between the ends `tanhEncl`
gives for the exponents `a`, `b` the search proposes; `r'`, which rounds to itself and is flushed to `r`, within `2^-11`
of the least magnitude between them of both ends. -/
def tanhCheck (ftz : Bool) (x : Nat) (a b : ℚ) (r' r : Nat) : Bool :=
  let q := (f32.ex ftz x).toRat
  let e := tanhEncl q a b
  let z := (f32.ex false r').toRat
  let d : ℚ := 1 / 2 ^ 11 * minAbs e.1 e.2
  (f32.ex ftz x).finNZ && decide (r < 2 ^ 32) && f32.flush ftz r' == r &&
    f32.round .rn false false (ofRat z) == some r' && (f32.model r').isNaN == false && tanhExps q a b &&
    decide (z - e.1 ≤ d ∧ e.2 - z ≤ d)

theorem tanhCheck_sound {ftz : Bool} {x : Nat} {a b : ℚ} {r' r : Nat} (h : tanhCheck ftz x a b r' r = true) :
    Holds .tanh ftz [x] r := by
  simp only [tanhCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hf, hr⟩, hfl⟩, hround⟩, hn⟩, he⟩, h1, h2⟩ := h
  refine ⟨hr, ?_⟩
  simp only [List.map_cons, List.map_nil, special_tanh hf]
  refine ⟨r', hfl, fun e he' => ?_⟩
  simp only [Fn.bound, Option.some.injEq] at he'
  subst he'
  obtain ⟨t1, t2⟩ := tanhEncl_sound he
  refine ⟨hn, ((f32.ex false r').toRat : ℝ), r', ?_, ⟨_, _, le_refl _, le_refl _, hround, hround⟩, by simp⟩
  simp only [Fn.real]
  rw [tp_neg11, zero_add]
  exact abs_sub_le_rel (by norm_num) t1 t2 h1 h2

/-- When the two-step bound applies (`Fn.bound`, S:12210–12219). The corner table takes precedence. -/
private def divBound (full : Bool) (a b : Ex) : Bool :=
  a.fin && (b.finNZ && (full || decide ((2 : ℚ) ^ (-126 : ℤ) ≤ |b.toRat|)))

/-- Outside the corner table check the word and flush, and the exact quotient where PTX bounds it. -/
def divCheck (full ftz : Bool) (a b r' r : Nat) : Bool :=
  let x := f32.ex ftz a
  let y := f32.ex ftz b
  let q := x.toRat / y.toRat
  ((Fn.div full).special [x, y]).isNone && decide (r < 2 ^ 32) && f32.flush ftz r' == r &&
    (!divBound full x y || ulpCheck f32 2 q q r')

theorem divCheck_sound {full ftz : Bool} {a b r' r : Nat} (h : divCheck full ftz a b r' r = true) :
    Holds (.div full) ftz [a, b] r := by
  simp only [divCheck, Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hs, hr⟩, hfl⟩, hu⟩ := h
  refine ⟨hr, ?_⟩
  simp only [List.map_cons, List.map_nil, hs]
  refine ⟨r', hfl, fun e he => ?_⟩
  simp only [Fn.bound] at he
  split at he
  next hb =>
    have bound : divBound full (f32.ex ftz a) (f32.ex ftz b) = true := by simpa [divBound] using hb
    simp only [bound, Bool.not_true, Bool.false_or] at hu
    cases he
    exact ulpCheck_sound (y := Fn.real (.div full) [((f32.ex ftz a).toRat : ℝ), ((f32.ex ftz b).toRat : ℝ)])
      (by simp [Fn.real]) (by simp [Fn.real]) hu
  next => contradiction

/-! ## The two-way decider and the search's candidates

* `checkApproxGives` decides `Holds` both ways for results outside the 32-bit word range and for the sources the corner
  table (`Fn.special`) covers.
* `approxChoices` gives the search its candidate results, each with a proof of `Holds`: the corner value, or words near
  the exact result that a check accepts. Its flag marks where the candidates may omit an admitted result. -/

open Lachesis.Float

/-- Round a rational into `(f32, .rn, ftz)`: `ofRat` carries the sign (+0 at zero). -/
def roundRatRn (ftz : Bool) (q : ℚ) : Option Nat := f32.round .rn ftz false (ofRat q)

/-- A word's ±2 step neighbours, as word arithmetic; the proved checks drop the ones a bound does not admit. -/
def nbrs (c : Nat) : List Nat := [c, c - 1, c + 1, c - 2, c + 2]

/-- A result `c` exactly the corner table gives (`g.special` outside the finite domain, rounded). -/
theorem holds_special_val {g : Fn} {ftz : Bool} {xs : List Nat} {e : Ex} {c : Nat} (hc : c < 2 ^ 32)
    (h : g.special (xs.map (f32.ex ftz)) = some e) (hr : f32.round .rn ftz false e = some c) :
    Holds g ftz xs c := ⟨hc, by simp only [h, hr]⟩

/-- Any NaN result where the corner table gives a NaN (`Fmt.round = none`, S:11218–11219). -/
theorem holds_special_nan {g : Fn} {ftz : Bool} {xs : List Nat} {e : Ex} {r : Nat} (hr2 : r < 2 ^ 32)
    (h : g.special (xs.map (f32.ex ftz)) = some e) (hr : f32.round .rn ftz false e = none)
    (hn : (f32.model r).isNaN = true) : Holds g ftz xs r := ⟨hr2, by simp only [h, hr]; exact hn⟩

/-- Decides `Holds g ftz xs r` where the word range or the corner table settles it: `some true` and `some false` carry a
proof (`checkApproxGives_true`, `checkApproxGives_false`). Where a bound applies, it gives `none`: a witness there needs
the word before the flush, which `approxChoices` proposes and proves through the checks above. -/
def checkApproxGives (g : Fn) (ftz : Bool) (xs : List Nat) (r : Nat) : Option Bool :=
  if r < 2 ^ 32 then
    match g.special (xs.map (f32.ex ftz)) with
    | some e => match f32.round .rn ftz false e with
      | some c => some (r == c)
      | none => some ((f32.model r).isNaN)
    | none => none
  else some false

theorem checkApproxGives_true {g : Fn} {ftz : Bool} {xs : List Nat} {r : Nat}
    (h : checkApproxGives g ftz xs r = some true) : Holds g ftz xs r := by
  unfold checkApproxGives at h
  split at h
  · rename_i hr2
    split at h
    · rename_i e he
      split at h
      · rename_i c hrnd
        simp only [Option.some.injEq, beq_iff_eq] at h
        subst h
        exact holds_special_val hr2 he hrnd
      · rename_i hrnd
        simp only [Option.some.injEq] at h
        exact holds_special_nan hr2 he hrnd h
    · simp at h
  · simp at h

theorem checkApproxGives_false {g : Fn} {ftz : Bool} {xs : List Nat} {r : Nat}
    (h : checkApproxGives g ftz xs r = some false) : ¬ Holds g ftz xs r := by
  unfold checkApproxGives at h
  intro hH
  obtain ⟨hr2, hH2⟩ := hH
  split at h
  · split at h
    · rename_i e he
      simp only [he] at hH2
      split at h
      · rename_i c hrnd
        simp only [hrnd] at hH2
        simp only [Option.some.injEq, beq_eq_false_iff_ne] at h
        exact h hH2
      · rename_i hrnd
        simp only [hrnd] at hH2
        simp only [Option.some.injEq] at h
        rw [h] at hH2; exact absurd hH2 (by simp)
    · simp at h
  · rename_i hge; exact hge hr2

/-- The corner-table choice and whether the table leaves the NaN payload open. -/
private def specialChoice (g : Fn) (ftz : Bool) (xs : List Nat) : Option (List { n // Holds g ftz xs n } × Bool) := do
  let e ← g.special (xs.map (f32.ex ftz))
  let rounded := f32.round .rn ftz false e
  let r := rounded.getD f32.canon
  if h : checkApproxGives g ftz xs r = some true then
    return ([⟨r, checkApproxGives_true h⟩], rounded.isNone)
  else return ([], true)

/-- `n` Newton steps for `√x` from a start above it; every iterate is `≥ √x` (AM–GM: `(h + x/h)/2 ≥ √x`). -/
def sqrtUp (x : ℚ) : Nat → ℚ → ℚ
  | 0, h => h
  | n + 1, h => sqrtUp x n ((h + x / h) / 2)

/-- A rational bracket of `√x` for `x > 0` (`lo² ≤ x ≤ hi²`, exactly): `hi` by Newton from a power of two near `√x`,
`lo = x / hi ≤ √x`. Used only to feed `sqrtCheck`/`rsqrtCheck`, which reverify `lo² ≤ · ≤ hi²` with integers. -/
def sqrtIv (x : ℚ) : ℚ × ℚ :=
  if x ≤ 0 then (0, 0)
  else
    let e : ℤ := (Nat.log2 x.num.natAbs : ℤ) - (Nat.log2 x.den : ℤ)
    let hi := sqrtUp x 8 ((2 : ℚ) ^ (e / 2 + 2))
    (x / hi, hi)

/-- Propose a bracket of `log2 x` by inverting `ex2Encl`. The integer endpoints come from the leading bits of the
numerator and denominator. Near the series' precision limit, try endpoints on either side of the midpoint.
`lg2Check` verifies the final bracket. -/
private def lg2Iv (x : ℚ) : ℚ × ℚ := Id.run do
  let n : ℤ := (x.num.natAbs.log2 : ℤ) - x.den.log2
  let mut lo : ℚ := n - 1
  let mut hi : ℚ := n + 1
  for _ in [:32] do
    let mid := (lo + hi) / 2
    let (a, b) := ex2Encl mid 14
    if b ≤ x then lo := mid
    else if x ≤ a then hi := mid
    else return (mid - 1 / 2 ^ 30, mid + 1 / 2 ^ 30)
  return (lo, hi)

/-- Exponents `a ≤ 2|q| / log 2 ≤ b` for `tanhEncl`: `2|q|` divided by each end of `log 2`'s bracket, `a` at most 64 so
its power stays small. `tanhExps` verifies them. -/
def tanhIv (q : ℚ) : ℚ × ℚ := (min 64 (2 * |q| / ln2hi), 2 * |q| / ln2lo)

/-- Every 32-bit word within two places of the exact quotient's rounding. At place zero both zero words occur.
The division check filters out NaNs. -/
private def divWords (c : Nat) : List Nat :=
  ([0, -1, 1, -2, 2] : List Int).flatMap fun d =>
    let p := f32.ord c + d
    if p < 0 then [f32.signMaskNat + p.natAbs]
    else if p = 0 then [0, f32.signMaskNat]
    else [p.toNat]

/-- For a positive result in `[lo, hi]` and relative error at most `e < 1`, the real rounded by the bound lies in
`[lo * (1 - e), hi * (1 + e)]`. Monotone round-to-nearest (Tools/ApproxMono.lean) puts its word between the rounded
endpoints. A root's range is exhausted only if every such word passes its check. -/
private def rootWords (e lo hi : ℚ) : List Nat :=
  match roundRatRn false (lo * (1 - e)), roundRatRn false (hi * (1 + e)) with
  | some a, some b => List.range' a (b + 1 - a)
  | _, _ => []

private def checkedChoices {g : Fn} {ftz : Bool} (xs words : List Nat) (check : Nat → Nat → Bool)
    (sound : ∀ {r' r}, check r' r = true → Holds g ftz xs r) : List { n // Holds g ftz xs n } :=
  words.filterMap fun r' =>
    let r := f32.flush ftz r'
    if h : check r' r = true then some ⟨r, sound h⟩ else none

/-- The candidates for a source outside the corner table, and whether the search leaves results open. -/
private def boundChoices (g : Fn) (ftz : Bool) (xs : List Nat) (dom : List Nat) : List { n // Holds g ftz xs n } × Bool :=
  let near := fun (q : ℚ) =>
    (nbrs ((roundRatRn false q).getD 0) ++ dom.map (· % 2 ^ 32)).eraseDups
  match g, xs with
  | .rcp, [x] =>
    (checkedChoices [x] (near (f32.ex ftz x).toRat⁻¹) (rcpCheck ftz x) (fun h => rcpCheck_sound h), true)
  | .ex2, [x] =>
    let (lo, hi) := ex2Ends (f32.ex ftz x).toRat
    (checkedChoices [x] (near ((lo + hi) / 2)) (ex2SeriesCheck ftz x) (fun h => ex2SeriesCheck_sound h), true)
  | .lg2, [x] =>
    let q := (f32.ex ftz x).toRat
    let (lo, hi) := lg2Iv q
    (checkedChoices [x] (near ((lo + hi) / 2)) (lg2Check ftz x lo hi) (fun h => lg2Check_sound h), true)
  | .tanh, [x] =>
    let q := (f32.ex ftz x).toRat
    let (a, b) := tanhIv q
    let e := tanhEncl q a b
    (checkedChoices [x] (near ((e.1 + e.2) / 2)) (tanhCheck ftz x a b) (fun h => tanhCheck_sound h), true)
  | .div full, [a, b] =>
    let ea := f32.ex ftz a
    let eb := f32.ex ftz b
    -- Where PTX leaves the result open, propose IEEE division, including its signed zeros and NaNs.
    let c := (f32.round .rn false false (ea.div eb)).getD f32.canon
    let bound := divBound full ea eb
    let words := if bound then divWords c else [c]
    (checkedChoices [a, b] words (divCheck full ftz a b) (fun h => divCheck_sound h), !bound)
  | .sqrt, [x] =>
    let (lo, hi) := sqrtIv (f32.ex ftz x).toRat
    let words := rootWords (1 / 2 ^ 23) lo hi
    let cs := checkedChoices [x] words (sqrtCheck ftz x lo hi) (fun h => sqrtCheck_sound h)
    (cs, cs.isEmpty || cs.length != words.length)
  | .rsqrt, [x] =>
    let (lo, hi) := sqrtIv (f32.ex ftz x).toRat⁻¹
    let words := rootWords rsqrtRelUpper lo hi
    let cs := checkedChoices [x] words (rsqrtCheck ftz x lo hi) (fun h => rsqrtCheck_sound h)
    (cs, cs.isEmpty || cs.length != words.length)
  | _, _ => ([], true)

/-- The corner table or the bound gives the search's choices and whether an admitted result may have been omitted. -/
def approxChoices (g : Fn) (ftz : Bool) (xs : List Nat) (dom : List Nat) : List { n // Holds g ftz xs n } × Bool :=
  let (cs, opened) := match specialChoice g ftz xs with
    | some cs => cs
    | none => boundChoices g ftz xs dom
  (cs, opened || cs.isEmpty)

end Lachesis.ApproxCheck
