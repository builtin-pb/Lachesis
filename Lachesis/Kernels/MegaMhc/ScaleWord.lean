import Kernels.MegaMhc.Row
import Kernels.MegaMhc.Scaling
import Kernels.MegaMoeEightGpus.NearSigmoid
import Kernels.FA4Causal.CloseKit

/-! # The scaling's instructions on nonnegative words

A nonnegative word is its own code, from zero up to infinity's code `top`, and `mag f32` is the number a code stands for, `2 ^ 128` for infinity. Here is what one addition, product and reciprocal of such words gives, at every size: the error is a half unit in the last place, subnormal results included, and an infinite sum comes only from operands that reach the overflow. -/

namespace Lachesis.MegaMhc.Scaling
open Lachesis.Float Lachesis.MegaMoeEightGpus.Near

set_option maxRecDepth 4096

/-- The magnitude of code `c`. -/
local notation "V" => mag f32

/-- Half a unit in the last place of `X`. -/
noncomputable def half (X : ℝ) : ℝ := max (X / 2^24) (1 / 2^150)

theorem half_mono {X Y : ℝ} (h : X ≤ Y) : half X ≤ half Y := by unfold half; gcongr
theorem half_nonneg (X : ℝ) : 0 ≤ half X := le_max_of_le_right (by positivity)

theorem V_nonneg (c : ℕ) : 0 ≤ V c := mag_nonneg _ _
theorem V_mono : Monotone V := (mag_strict f32).monotone
theorem V_zero : V 0 = 0 := by unfold mag sig; simp
theorem V_top : V top = 2^128 := mag_least.2.2.2.2
theorem V_normal : V (2^23) = 1 / 2^126 := mag_least.2.1

/-- A rounding whose exponent has no upper limit is within half a unit. -/
theorem mag_near (s : Bool) (n : ℕ) {d : ℕ} (hd : 0 < d) (q : ℤ) :
    |V (if n = 0 then 0 else f32.mag .rn s false n d q) - (n:ℝ) / d * 2^q| ≤ half ((n:ℝ) / d * 2^q) := by
  obtain ⟨L, hl, hi, lo, r, hr, he⟩ := f32.grid_rn s n hd q
  rw [he]
  have x0 : 0 ≤ (n : ℝ) / d * 2 ^ q := by positivity
  generalize (n : ℝ) / d * 2 ^ q = x at *
  have hs := abs_le.1 hr
  have hu : r ≤ 2 * 2 ^ f32.fracWidth := by
    have h := mul_lt_mul_of_pos_right hi (by positivity : (0 : ℝ) < 2 ^ ((f32.fracWidth : ℤ) - L))
    rw [← zpow_add₀ two_ne_zero, show L + 1 + ((f32.fracWidth : ℤ) - L) = (f32.fracWidth : ℤ) + 1 by ring, zpow_add₀ two_ne_zero, zpow_natCast, zpow_one] at h
    by_contra! hh
    have : (2 : ℝ) * 2 ^ f32.fracWidth + 1 ≤ r := by exact_mod_cast (Nat.succ_le_of_lt hh)
    linarith
  have hn : 1 - (f32.exponentBias : ℤ) < L → 2 ^ f32.fracWidth ≤ r := fun h => by
    have ht := mul_le_mul_of_nonneg_right (lo h) (by positivity : (0 : ℝ) ≤ 2 ^ ((f32.fracWidth : ℤ) - L))
    rw [← zpow_add₀ two_ne_zero, add_sub_cancel, zpow_natCast] at ht
    by_contra! hh
    have : (r : ℝ) + 1 ≤ 2 ^ f32.fracWidth := by exact_mod_cast (Nat.succ_le_of_lt hh)
    linarith
  rw [mag_place f32 hl hu hn]
  have pow : (0 : ℝ) < 2 ^ (L - f32.fracWidth) := by positivity
  have back : ((r : ℝ) - x * 2 ^ ((f32.fracWidth : ℤ) - L)) * 2 ^ (L - f32.fracWidth) = r * 2 ^ (L - f32.fracWidth) - x := by
    rw [sub_mul, mul_assoc x, ← zpow_add₀ two_ne_zero, sub_add_sub_cancel, sub_self, zpow_zero, mul_one]
  have err : |(r:ℝ) * 2 ^ (L - f32.fracWidth) - x| ≤ 2 ^ L / 2^24 := by
    rw [← back, abs_mul, abs_of_pos pow]
    refine (mul_le_mul_of_nonneg_right hr pow.le).trans (le_of_eq ?_)
    rw [zpow_sub₀ two_ne_zero, show ((f32.fracWidth : ℕ) : ℤ) = 23 from rfl]; norm_num; ring
  refine err.trans ?_
  rcases hl.eq_or_lt with h | h
  · refine le_trans (le_of_eq ?_) (le_max_right _ _)
    rw [← h, show (1 - (f32.exponentBias : ℤ)) = -126 from rfl]; norm_num
  · exact le_trans (div_le_div_of_nonneg_right (lo h) (by positivity)) (le_max_left _ _)

/-- **One rounded result**: the sign of the exact number, a code near its magnitude, or infinity where that reaches the overflow. -/
theorem rnd {o : Arith} {xs : List ℕ} {w : ℕ} {s : Bool} {n : ℕ} {q : ℤ} (g : FP o xs w)
    (ev : o.eval .rn (xs.map (f32.ex false)) = .num s n 1 q) :
    ∃ c ≤ top, w = f32.sign s + c ∧ (n = 0 → c = 0) ∧
      (c = top → 2^128 ≤ (n:ℝ) * 2^q + half (n * 2^q)) ∧ (c ≠ top → |V c - n * 2^q| ≤ half (n * 2^q)) := by
  have h := mag_near s n one_pos q
  rw [Nat.cast_one, div_one] at h
  have hr : f32.round .rn false false (.num s n 1 q) = some (f32.sign s + min (if n = 0 then 0 else f32.mag .rn s false n 1 q) top) := by
    simp only [Fmt.round, show f32.low = 0 from rfl, pow_zero, mul_one, Option.map_id']
    generalize (if n = 0 then 0 else f32.mag .rn s false n 1 q) = r
    split
    next h => rw [min_eq_left (by rw [top_eq]; omega)]
    next h => rw [min_eq_right (by rw [top_eq]; omega)]; cases s <;> rfl
  have hw := flt_word (by rw [ev]; exact hr) g
  have hz : n = 0 → (if n = 0 then 0 else f32.mag .rn s false n 1 q) = 0 := fun h => ite_eq_left h
  generalize (if n = 0 then 0 else f32.mag .rn s false n 1 q) = r at *
  refine ⟨min r top, min_le_right _ _, hw, fun h => by rw [hz h]; rfl, fun ht => ?_, fun ht => ?_⟩
  · have := V_mono (min_eq_right_iff.1 ht)
    rw [V_top] at this
    linarith [(abs_le.1 h).2]
  · rwa [min_eq_left (by by_contra! h; exact ht (min_eq_right h.le))]

/-! ## Codes as words -/

theorem ex_top : f32.ex false top = .inf false := by decide +kernel

theorem ex_fin {c : ℕ} (h : c < top) : f32.ex false c = coded f32 false c := by
  have := ex_code o32 false (c := c) (by rw [top_eq] at h; omega)
  rwa [show f32.sign false + c = c from Nat.zero_add c] at this

theorem fin_code {c : ℕ} (h : c < top) : (f32.ex false c).fin = true ∧ value c = V c := by
  unfold value; rw [ex_fin h]
  exact ⟨rfl, by rw [coded_value]; simp⟩

theorem code_of_abs {w c : ℕ} (hc : c ≤ top) (h : w = f32.sign false + c) : w ≤ top ∧ w = c := by
  have : f32.sign false = 0 := rfl
  omega

/-- **A sum of finite numbers**, both of them codes or the sum positive. -/
theorem add_fin {a b w : ℕ} (g : FP .add [a,b] w) (ha : (f32.ex false a).fin = true) (hb : (f32.ex false b).fin = true)
    (hs : (a < top ∧ b < top) ∨ 0 < value a + value b) :
    w ≤ top ∧ (w = top → 2^128 ≤ value a + value b + half (value a + value b)) ∧
      (w ≠ top → |V w - (value a + value b)| ≤ half (value a + value b)) := by
  obtain ⟨s, n, q, ex⟩ := numbered ha
  obtain ⟨t, r, p, ey⟩ := numbered hb
  obtain ⟨u, m, k, e1, e2⟩ := add_num s t n r q p
  have hu : u = false := by
    rcases hs with ⟨h1, h2⟩ | h
    · rw [ex_fin h1, coded, Ex.num.injEq] at ex
      rw [ex_fin h2, coded, Ex.num.injEq] at ey
      rw [← ex.1, ← ey.1] at e1
      have := (Ex.num.inj e1).1
      rw [← this]
      simp only [Ex.over, Bool.false_eq_true, ite_false, one_mul, beq_self_eq_true, ite_true]
      split
      · rfl
      · simp only [decide_eq_false_iff_not, not_lt]; positivity
    · unfold value at h
      rw [ex, ey, ← e2, num_value] at h
      cases u
      · rfl
      · simp only [ite_true, neg_one_mul] at h
        have : 0 ≤ (m : ℝ) / (1 : ℕ) * 2 ^ k := by positivity
        linarith
  subst hu
  have hv : value a + value b = m * 2^k := by
    unfold value; rw [ex, ey, ← e2, num_value]; simp
  obtain ⟨c, h1, h2, -, h3, h4⟩ := rnd g (by simp only [List.map_cons, List.map_nil, Arith.eval, ex, ey]; exact e1)
  obtain ⟨h5, rfl⟩ := code_of_abs h1 h2
  rw [hv]
  exact ⟨h5, h3, h4⟩

/-- **A sum of two codes**, infinity among them. -/
theorem add_code {a b w : ℕ} (g : FP .add [a,b] w) (ha : a ≤ top) (hb : b ≤ top) :
    w ≤ top ∧ (w ≠ top → a < top ∧ b < top ∧ |V w - (V a + V b)| ≤ half (V a + V b)) ∧
      (w = top → 2^128 ≤ V a + V b + half (V a + V b)) := by
  by_cases h : a < top ∧ b < top
  · have h1 := fin_code h.1
    have h2 := fin_code h.2
    have := add_fin g h1.1 h2.1 (.inl h)
    rw [h1.2, h2.2] at this
    exact ⟨this.1, fun hw => ⟨h.1, h.2, this.2.2 hw⟩, this.2.1⟩
  · have hw : w = top := by
      refine flt_word ?_ g
      simp only [List.map_cons, List.map_nil, Arith.eval]
      by_cases h1 : a < top
      · obtain rfl : b = top := by omega
        rw [ex_top, ex_fin h1, show (coded f32 false a).add .rn (.inf false) = .inf false from rfl]; decide +kernel
      · obtain rfl : a = top := by omega
        by_cases h2 : b < top
        · rw [ex_top, ex_fin h2, show (Ex.inf false).add .rn (coded f32 false b) = .inf false from rfl]; decide +kernel
        · obtain rfl : b = top := by omega
          decide +kernel
    subst hw
    refine ⟨le_rfl, fun h => absurd rfl h, fun _ => ?_⟩
    have : 2^128 ≤ V a + V b := by
      have h1 := V_nonneg a; have h2 := V_nonneg b
      by_cases h3 : a < top
      · obtain rfl : b = top := by omega
        rw [V_top]; linarith
      · obtain rfl : a = top := by omega
        rw [V_top]; linarith
    linarith [half_nonneg (V a + V b)]

/-- **A product of two finite codes.** -/
theorem mul_code {a b w : ℕ} (g : FP .mul [a,b] w) (ha : a < top) (hb : b < top) (hs : V a * V b ≤ 2^100) :
    w < top ∧ |V w - V a * V b| ≤ half (V a * V b) ∧ (V a * V b = 0 → w = 0) := by
  obtain ⟨c, h1, h2, h0, h3, h4⟩ := rnd (s := false) (n := sig 23 a * sig 23 b) (q := last 127 23 a + last 127 23 b) g (by
    simp only [List.map_cons, List.map_nil, Arith.eval, ex_fin ha, ex_fin hb]; rfl)
  have hv : ((sig 23 a * sig 23 b : ℕ) : ℝ) * 2^(last 127 23 a + last 127 23 b) = V a * V b := by
    unfold mag; rw [zpow_add₀ two_ne_zero, show f32.fracWidth = 23 from rfl, show f32.exponentBias = 127 from rfl]; push_cast; ring
  obtain ⟨h5, rfl⟩ := code_of_abs h1 h2
  rw [hv] at h3 h4
  have ht : w ≠ top := fun h => by
    have h6 := h3 h
    have : half (V a * V b) ≤ 2^100 := max_le (by linarith [mul_nonneg (V_nonneg a) (V_nonneg b)]) (by norm_num)
    norm_num at h6 this hs; linarith
  refine ⟨by omega, h4 ht, fun hz => h0 ?_⟩
  rw [← hv, mul_eq_zero] at hz
  exact_mod_cast hz.resolve_right (by positivity)

/-! ## The reciprocal -/

/-- The correct rounding of a real, within half a unit. -/
theorem rounds_half {y : ℝ} {c : ℕ} (h : Rounds f32 y c) (y0 : 0 ≤ y) (y1 : y ≤ 2^127) :
    c < top ∧ |V c - y| ≤ half y := by
  obtain ⟨a, b, ha, hb, ra, rb⟩ := h
  have key : ∀ r : ℚ, a ≤ r → r ≤ b → 0 ≤ r → (r:ℝ) ≤ 2^127 → c < top ∧ |V c - r| ≤ half r := fun r h1 h2 h3 h4 => by
    have h5 := f32_round_between ra rb h1 h2
    have h6 : ((r.num.natAbs : ℕ) : ℝ) / (r.den : ℕ) * 2 ^ (0 : ℤ) = r := by
      have := natAbs_div_den r
      rw [abs_of_nonneg h3] at this
      rw [zpow_zero, mul_one]
      have := congrArg (Rat.cast (K := ℝ)) this
      simpa only [Rat.cast_div, Rat.cast_natCast] using this
    have h7 := mag_near false r.num.natAbs r.den_pos 0
    rw [h6] at h7
    simp only [ofRat, h3.not_gt, decide_false, Fmt.round, show f32.low = 0 from rfl, pow_zero, mul_one, Option.map_id', show f32.sign false = 0 from rfl, Nat.zero_add] at h5
    generalize (if r.num.natAbs = 0 then 0 else f32.mag .rn false false r.num.natAbs r.den 0) = m at h5 h7
    have h8 : m < top := by
      by_contra! h
      have h9 := V_mono h
      rw [V_top] at h9
      have : half r ≤ 2^104 := max_le (by linarith) (by norm_num)
      have := (abs_le.1 h7).2
      norm_num at *; linarith
    rw [ite_eq_left (by rw [top_eq] at h8; omega)] at h5
    obtain rfl := Option.some.inj h5
    exact ⟨h8, h7⟩
  have hab : a ≤ b := by exact_mod_cast ha.trans hb
  have k1 := key (max a 0) (le_max_left _ _) (max_le hab (by exact_mod_cast y0.trans hb)) (le_max_right _ _)
    (by push_cast; exact max_le (ha.trans y1) (by positivity))
  have k2 := key (min b (2^127)) (le_min hab (by exact_mod_cast ha.trans y1)) (min_le_left _ _) (le_min (by exact_mod_cast y0.trans hb) (by positivity))
    (by push_cast; exact min_le_right _ _)
  have l1 : ((max a 0 : ℚ) : ℝ) ≤ y := by push_cast; exact max_le ha y0
  have l2 : y ≤ ((min b (2^127) : ℚ) : ℝ) := by push_cast; exact le_min hb y1
  generalize ((max a 0 : ℚ) : ℝ) = A at *
  generalize ((min b (2^127) : ℚ) : ℝ) = B at *
  refine ⟨k1.1, abs_le.2 ⟨?_, ?_⟩⟩
  · have h1 := (abs_le.1 k2.2).1
    have : B - half B ≥ y - half y := by
      have : half B ≤ half y + (B - y) := by
        unfold half
        refine max_le ?_ ?_
        · linarith [le_max_left (y/2^24) (1/2^150)]
        · linarith [le_max_right (y/2^24) (1/2^150)]
      linarith
    linarith
  · linarith [(abs_le.1 k1.2).2, half_mono l1]

/-- One step up from a code. -/
theorem step_code (c : ℕ) : V (c + 1) ≤ V c + 2 * max (V c / 2^24) (1 / 2^150) := by
  rw [mag_succ]
  have h : (2:ℝ)^last f32.exponentBias f32.fracWidth c ≤ 2 * max (V c / 2^24) (1 / 2^150) := by
    unfold mag sig last
    rw [show f32.exponentBias = 127 from rfl, show f32.fracWidth = 23 from rfl]
    by_cases h : c / 2^23 = 0
    · rw [h]; refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
      norm_num
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      rw [ite_eq_right h]
      have : (0:ℝ) < 2 ^ (((max (c / 2 ^ 23) 1 : ℕ) : ℤ) - (127 : ℕ) - (23 : ℕ)) := by positivity
      generalize (2:ℝ) ^ (((max (c / 2 ^ 23) 1 : ℕ) : ℤ) - (127 : ℕ) - (23 : ℕ)) = P at *
      push_cast
      have h2 : (0:ℝ) ≤ ((c % 2^23 : ℕ) : ℝ) * P := by positivity
      push_cast at h2
      linarith
  linarith

/-- **The reciprocal of a normal code**: at most 3.01 half units too large, and as near below where it is no subnormal. Of infinity it is zero. -/
theorem rcp_code {d r : ℕ} (h : Float.Holds .rcp true [d] r) (hd : d ≤ top) (hn : 2^23 ≤ d) :
    r < top ∧ (d = top → r = 0) ∧ (d < top → V r ≤ (V d)⁻¹ * (1 + 3.01 / 2^24) ∧
      (V d ≤ 2^100 → (V d)⁻¹ * (1 - 3.01 / 2^24) ≤ V r)) := by
  obtain ⟨-, h⟩ := h
  rcases Nat.lt_or_eq_of_le hd with h1 | rfl
  · have w : Word f32 d false d := ⟨by rw [top_eq] at h1; omega, (Nat.zero_add d).symm⟩
    simp only [List.map_cons, List.map_nil, ex_flush w, ite_eq_right (not_lt.2 hn)] at h
    obtain ⟨n, hn'⟩ : ∃ n, sig 23 d = n + 1 := ⟨sig 23 d - 1, by unfold sig; split <;> omega⟩
    have hv : ((Ex.num false (n + 1) 1 (last 127 23 d)).toRat : ℝ) = V d := by
      have := coded_value f32 false d
      rw [coded, show sig f32.fracWidth d = n + 1 from hn'] at this
      refine Eq.trans this ?_; simp
    rw [hn'] at h
    simp only [Fn.special, Ex.finNZ, ite_true, Fn.bound, Option.some.injEq, forall_eq', Fn.real, List.map_cons, List.map_nil, hv] at h
    obtain ⟨r', hf, hr⟩ := h
    have lo := V_mono hn
    rw [V_normal] at lo
    have hi : V d ≤ 2 ^ 128 := by rw [← V_top]; exact V_mono h1.le
    generalize V d = Q at *
    have Q0 : 0 < Q := lt_of_lt_of_le (by positivity) lo
    have y0 : 0 < Q⁻¹ := by positivity
    have ylo : (1 : ℝ) / 2 ^ 128 ≤ Q⁻¹ := by rw [one_div]; exact inv_anti₀ Q0 hi
    have yhi : Q⁻¹ ≤ 2^126 := by have := inv_anti₀ (by norm_num) lo; norm_num at this ⊢; exact this
    have small : Q ≤ 2 ^ 100 → (1 : ℝ) / 2 ^ 100 ≤ Q⁻¹ := fun h => by rw [one_div]; exact inv_anti₀ Q0 h
    generalize Q⁻¹ = y at *
    obtain ⟨c, hc, hm⟩ := stepped hf hr
    obtain ⟨k1, k2⟩ := rounds_half hc y0.le (yhi.trans (by norm_num))
    have k3 := abs_le.1 k2
    have hh : half y ≤ y / 2^24 + 1/2^150 := max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
    have hc1 : 1 < c := by
      by_contra! h
      have := V_mono h
      rw [mag_least.1] at this
      norm_num at *; linarith
    obtain ⟨m, g1, g2, g3, rfl⟩ := hm hc1 k1.le
    have up := (V_mono g2).trans (step_code c)
    have down := (V_mono g3).trans (step_code m)
    have hm : V m ≤ y + 3.0001 * max (y/2^24) (1/2^150) := by
      have : max (V c / 2^24) (1/2^150) ≤ 1.00001 * max (y/2^24) (1/2^150) := by
        have e1 := le_max_left (y/2^24) (1/2^150); have e2 := le_max_right (y/2^24) (1/2^150)
        unfold half at k3
        refine max_le ?_ ?_
        · linarith [k3.2]
        · linarith [show (0:ℝ) < 1/2^150 by positivity]
      unfold half at k3
      linarith [k3.2, le_max_right (y/2^24) (1/2^150), show (0:ℝ) < 1/2^150 by positivity]
    by_cases big : m < 2^23
    · rw [ite_eq_left big]
      refine ⟨by decide, fun h => absurd h h1.ne, fun _ => ⟨by rw [V_zero]; positivity, fun h => ?_⟩⟩
      exfalso
      have := V_mono big.le
      rw [V_normal] at this
      have : max (V m / 2^24) (1/2^150) ≤ 1/2^126 := max_le (by norm_num at *; linarith) (by norm_num)
      have := small h
      generalize max (V m / 2^24) (1/2^150) = e at *
      norm_num at *; linarith
    · rw [ite_eq_right big]
      have hl := V_mono (not_lt.1 big)
      rw [V_normal] at hl
      refine ⟨?_, fun h => absurd h h1.ne, fun _ => ⟨?_, fun h => ?_⟩⟩
      · rcases Nat.lt_or_eq_of_le g1 with h | rfl
        · exact h
        rw [V_top] at hm
        have : max (y/2^24) (1/2^150) ≤ 2^103 := max_le (by linarith) (by norm_num)
        generalize max (y/2^24) (1/2^150) = e at *
        norm_num at *; linarith
      · rcases max_cases (y/2^24) (1/2^150) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hm
        · norm_num at *; linarith
        · norm_num at *; linarith
      · have := small h
        have e : half y = y/2^24 := max_eq_left (by norm_num at *; linarith)
        have e' : max (V m / 2^24) (1/2^150) = V m / 2^24 := max_eq_left (by norm_num at *; linarith)
        rw [e] at k3; rw [e'] at down
        norm_num at *; linarith
  · rw [show List.map (f32.ex true) [top] = [Ex.inf false] by decide +kernel] at h
    exact ⟨by have : r = 0 := h
              subst this; decide, fun _ => h, fun h => absurd h (lt_irrefl _)⟩

end Lachesis.MegaMhc.Scaling
