import Kernels.MegaMhc.ScaleRow

/-! # Gain: four weights add up to at most `1 + 0.5 / 10 ^ 6`

Every pass count ends with a column scaling, whose four new entries add up to at most that when its divisor is normal (`share_sum`). An epsilon in the normal range makes every divisor normal. Below it, each row and each column keeps an entry of at least 0.04 from the first column scaling on (`State`), and the first columns' divisors are normal either because epsilon is at least 1677724 least subnormals or because the logits' spread is at most 85. A NaN anywhere in the seed reaches all sixteen results, so one result that is no NaN shows there was none. -/

namespace Lachesis.MegaMhc.Scaling
open Lachesis.Float Lachesis.MegaMoeEightGpus.Near

set_option maxRecDepth 4096
local notation "V" => mag f32

/-! ## The seed's product and sum -/

theorem fma_code {x y z w : ℕ} (g : FP .fma [x,y,z] w) (hx : (f32.ex false x).fin = true) (hy : (f32.ex false y).fin = true)
    (hz : (f32.ex false z).fin = true) (h0 : 0 < value x * value y + value z) :
    w ≤ top ∧ (w = top → 2^128 ≤ value x * value y + value z + half (value x * value y + value z)) ∧
      (w ≠ top → |V w - (value x * value y + value z)| ≤ half (value x * value y + value z)) := by
  obtain ⟨s, n, q, ex⟩ := numbered hx
  obtain ⟨t, r, p, ey⟩ := numbered hy
  obtain ⟨s', n', q', ez⟩ := numbered hz
  obtain ⟨u, m, k, e1, e2⟩ := add_num (s != t) s' (n * r) n' (q + p) q'
  rw [mul_num] at e2
  have hv : value x * value y + value z = ((Ex.num u m 1 k).toRat : ℝ) := by unfold value; rw [ex, ey, ez, e2]
  rw [hv, num_value] at h0
  have hu : u = false := by
    cases u
    · rfl
    · simp only [ite_true, neg_one_mul] at h0
      have : 0 ≤ (m : ℝ) / (1 : ℕ) * 2 ^ k := by positivity
      linarith
  subst hu
  obtain ⟨c, h1, h2, -, h3, h4⟩ := rnd g (by simp only [List.map_cons, List.map_nil, Arith.eval, ex, ey, ez]; exact e1)
  obtain ⟨h5, rfl⟩ := code_of_abs h1 h2
  rw [hv, num_value]; simp only [Bool.false_eq_true, ite_false, one_mul, Nat.cast_one, div_one]
  exact ⟨h5, h3, h4⟩

theorem fin_le {w : ℕ} (h : (f32.ex false w).fin = true) : value w ≤ 2^128 - 2^104 := by
  obtain ⟨s, c, hc, e, -⟩ := fin_word h
  have h1 : V c ≤ 2^128 - 2^104 := by
    have := V_mono (show c ≤ f32.maxFin by rw [top_eq] at hc; omega)
    rw [show V f32.maxFin = (16777215 : ℕ) * 2^(104:ℤ) from rfl] at this
    refine this.trans (le_of_eq (by norm_num))
  unfold value; rw [e, coded_value]
  have := V_nonneg c
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> [linarith; (norm_num at *; linarith)]

theorem exp_low (k : ℕ) : 0.9999 * (2.7182818286^k)⁻¹ ≤ Real.exp (-(k * 1) + -0.0001) := by
  rw [Real.exp_add, Real.exp_neg, Real.exp_natCast_mul, mul_comm]
  have a1 := Real.add_one_le_exp (-0.0001 : ℝ)
  exact mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le k)) (by linarith) (by norm_num) (by positivity)

/-- What a row's seed is: finite, and for an epsilon below the normal numbers at most 1.01, with one entry of at least 0.24, and each entry high enough. -/
theorem seed_row {eps : ℕ} {x y : ℕ → ℕ} (h : FirstRow eps x y) (hf : (f32.ex false eps).fin = true) (h0 : 0 ≤ value eps)
    (hc : 1677724 / 2^149 ≤ value eps ∨ ((∀ i < 4, (f32.ex false (x i)).fin = true) ∧ ∀ i < 4, ∀ j < 4, |value (x i) - value (x j)| ≤ 85)) :
    ((∀ l < 4, IsNan (y l)) ∧ ¬∀ i < 4, (f32.ex false (x i)).fin = true) ∨ ((∀ i < 4, y i < top) ∧ (value eps < 1 / 2^126 → (∀ i < 4, V (y i) ≤ 1.01) ∧ (∃ i < 4, 0.24 ≤ V (y i)) ∧
      ∀ i < 4, value eps - 2.501 / 2^149 ≤ V (y i) ∧ (1677724 / 2^149 ≤ value eps ∨ 2 / 2^126 ≤ V (y i)))) := by
  refine (first_row h).imp_right ?_
  rintro ⟨P, low, ⟨m, m1, m2, m3⟩, e, r, he, hr⟩
  have hE := fin_le hf
  generalize hEE : value eps = E at *
  have S2 : ∑ i ∈ Finset.range 4, value (e i) ≤ 4.001 := by
    have a1 := (he 0 (by decide)).2.2.1; have a2 := (he 1 (by decide)).2.2.1; have a3 := (he 2 (by decide)).2.2.1; have a4 := (he 3 (by decide)).2.2.1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num at *; linarith
  have S1 : 0.9999 ≤ ∑ i ∈ Finset.range 4, value (e i) := by
    have h := (he m m1).2.2.2.1 m2 m3
    have a1 := (he 0 (by decide)).2.1; have a2 := (he 1 (by decide)).2.1; have a3 := (he 2 (by decide)).2.1; have a4 := (he 3 (by decide)).2.1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    interval_cases m <;> norm_num at * <;> linarith
  generalize ∑ i ∈ Finset.range 4, value (e i) = S at *
  have rb : ∀ i < 4, 0.2499 ≤ value (r i) ∧ value (r i) ≤ 1.0002 := fun i hi => by
    have := abs_le.1 (hr i hi).2.1
    constructor
    · by_contra! h; nlinarith
    · by_contra! h; nlinarith
  -- the exponentials of the second alternative
  have big : ((∀ i < 4, (f32.ex false (x i)).fin = true) ∧ ∀ i < 4, ∀ j < 4, |value (x i) - value (x j)| ≤ 85) → ∀ i < 4, 9.6 / 10^38 ≤ value (e i) := fun ⟨k1, k2⟩ i hi => by
    have k := abs_le.1 (k2 i hi m m1)
    rw [m3] at k
    obtain ⟨W, w1, w2⟩ := (he i hi).2.2.2.2 (k1 i hi) (by linarith)
    have w1 := abs_le.1 w1; have w2 := abs_le.1 w2
    have hW : -85.0001 ≤ W := by norm_num at *; linarith
    have hx : 1.2 / 10^37 ≤ Real.exp W := by
      refine le_trans ?_ (Real.exp_le_exp.2 hW)
      exact le_trans (by norm_num) ((exp_low 85).trans (le_of_eq (by norm_num)))
    norm_num at *; linarith
  have q : ∀ i < 4, -(2.0005 / 2^149) ≤ value (e i) * value (r i) ∧ value (e i) * value (r i) ≤ 1.0004 := fun i hi => by
    obtain ⟨-, a1, a2, -⟩ := he i hi
    obtain ⟨b1, b2⟩ := rb i hi
    constructor
    · by_cases h : 0 ≤ value (e i)
      · exact le_trans (by norm_num) (mul_nonneg h (by linarith))
      · push Not at h
        have := mul_le_mul_of_nonpos_left b2 h.le
        norm_num at *; linarith
    · by_cases h : 0 ≤ value (e i)
      · have := mul_le_mul a2 b2 (by linarith) (by norm_num)
        norm_num at *; linarith
      · push Not at h
        have := mul_nonpos_of_nonpos_of_nonneg h.le (by linarith : 0 ≤ value (r i))
        linarith
  have qb : (∀ i < 4, 2.39 / 10^38 ≤ value (e i) * value (r i)) ∨ 1677724 / 2^149 ≤ E := by
    rcases hc with h | h
    · exact .inr h
    · exact .inl fun i hi => le_trans (by norm_num) (mul_le_mul (big h i hi) (rb i hi).1 (by norm_num) (le_trans (by norm_num) (big h i hi)))
  have pos : ∀ i < 4, 0 < value (e i) * value (r i) + E := fun i hi => by
    rcases qb with h | h
    · have := h i hi; norm_num at *; linarith
    · have := (q i hi).1; norm_num at *; linarith
  have code : ∀ i < 4, y i < top ∧ |V (y i) - (value (e i) * value (r i) + E)| ≤ half (value (e i) * value (r i) + E) := fun i hi => by
    obtain ⟨c1, c2, c3⟩ := fma_code (hr i hi).2.2 (he i hi).1 (hr i hi).1 hf (by rw [hEE]; exact pos i hi)
    rw [hEE] at c2 c3
    have ht : y i ≠ top := fun h => by
      have a := c2 h
      have b := half_le (X := value (e i) * value (r i) + E) (K := 2^128 - 2^104 + 2) (by linarith [(q i hi).2]) (by norm_num)
      have := (q i hi).2
      norm_num at *; linarith
    exact ⟨lt_of_le_of_ne c1 ht, c3 ht⟩
  refine ⟨fun i hi => (code i hi).1, fun hs => ⟨fun i hi => ?_, ⟨m, m1, ?_⟩, fun i hi => ⟨?_, ?_⟩⟩⟩
  · have a := (abs_le.1 (code i hi).2).2
    have b := half_le (X := value (e i) * value (r i) + E) (K := 1.001) (by have := (q i hi).2; norm_num at *; linarith) (by norm_num)
    have := (q i hi).2
    norm_num at *; linarith
  · have a := (abs_le.1 (code m m1).2).1
    have e1 := (he m m1).2.2.2.1 m2 m3
    rw [e1, one_mul] at a
    have b := half_le (X := value (r m) + E) (K := 1.001) (by have := (rb m m1).2; norm_num at *; linarith) (by norm_num)
    have := (rb m m1).1
    norm_num at *; linarith
  · have a := (abs_le.1 (code i hi).2).1
    have c := (q i hi).1
    rcases le_total (value (e i) * value (r i) + E) (1/2^126) with h | h
    · have b := half_le h le_rfl
      norm_num at *; linarith
    · have b := half_le le_rfl h
      norm_num at *; linarith
  · rcases qb with h | h
    · right
      have a := (abs_le.1 (code i hi).2).1
      have c := h i hi
      have b := half_le (X := value (e i) * value (r i) + E) le_rfl (by norm_num at *; linarith)
      norm_num at *; linarith
    · exact .inl h

/-! ## Every division of a line -/

/-- One line's division, with what the lines across it keep. -/
theorem line {a b eps : ℕ} (hm : Masks a b) {x y : ℕ → ℕ} (h : Rescale eps [a,b] x y) (hf : (f32.ex false eps).fin = true) (h0 : 0 ≤ value eps)
    (hx : ∀ i < 4, x i < top)
    (hs : value eps < 1 / 2^126 → (∀ i < 4, V (x i) ≤ 1.01) ∧ value eps ≤ 0.2501 * ∑ i ∈ Finset.range 4, V (x i) ∧ 1 / 2^126 + 1.5 / 2^149 ≤ value eps + ∑ i ∈ Finset.range 4, V (x i)) :
    (∀ i < 4, y i < top) ∧ ∑ i ∈ Finset.range 4, V (y i) ≤ 1 + 0.5 / 10^6 ∧
      (value eps < 1 / 2^126 → (∀ i < 4, V (y i) ≤ 1.01) ∧ (∃ i < 4, 0.17 ≤ V (y i)) ∧ ∀ i < 4, 0.04 ≤ V (x i) → V (x i) / 4.1 ≤ V (y i)) := by
  have hn : 1 / 2^126 ≤ value eps ∨ 1 / 2^126 + 1.5 / 2^149 ≤ value eps + ∑ i ∈ Finset.range 4, V (x i) :=
    (le_or_gt (1 / 2^126) (value eps)).imp_right fun h => (hs h).2.2
  have sh := share hm h hx hf h0 rfl hn
  have sum := share_sum hm h hx hf h0 rfl hn
  refine ⟨fun i hi => (sh i hi).1, sum, fun hE => ⟨fun i hi => ?_, ?_⟩⟩
  · have := (Finset.single_le_sum (f := fun i => V (y i)) (fun _ _ => V_nonneg _) (Finset.mem_range.2 hi)).trans sum
    norm_num at *; linarith
  obtain ⟨u, k1, k2⟩ := hs hE
  have S4 : ∑ i ∈ Finset.range 4, V (x i) ≤ 4.04 := by
    have a1 := u 0 (by decide); have a2 := u 1 (by decide); have a3 := u 2 (by decide); have a4 := u 3 (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num at *; linarith
  have M : ∃ i < 4, (∑ i ∈ Finset.range 4, V (x i)) / 4 ≤ V (x i) := by
    by_contra! h
    have a1 := h 0 (by decide); have a2 := h 1 (by decide); have a3 := h 2 (by decide); have a4 := h 3 (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at a1 a2 a3 a4
    linarith
  have T0 : 0 < value eps + ∑ i ∈ Finset.range 4, V (x i) := lt_of_lt_of_le (by positivity) k2
  have T1 : value eps + ∑ i ∈ Finset.range 4, V (x i) ≤ 4.05 := by norm_num at *; linarith
  have lo : ∀ i < 4, _ := fun i hi => (sh i hi).2.2 (T1.trans (by norm_num))
  have T2 : value eps + ∑ i ∈ Finset.range 4, V (x i) ≤ 1.2501 * ∑ i ∈ Finset.range 4, V (x i) := by linarith
  generalize ∑ i ∈ Finset.range 4, V (x i) = S at *
  generalize value eps + S = T at *
  constructor
  · obtain ⟨i, hi, hM⟩ := M
    have : 0.1999 ≤ V (x i) / T := (le_div_iff₀ T0).2 (by linarith)
    exact ⟨i, hi, by have := lo i hi; norm_num at *; linarith⟩
  · intro i hi hv
    have : V (x i) / 4.05 ≤ V (x i) / T := div_le_div_of_nonneg_left (V_nonneg _) T0 T1
    have := lo i hi
    norm_num at *; linarith

/-! ## Every pass -/

/-- What holds after each column scaling. -/
structure State (eps : ℕ) (z : ℕ → ℕ → ℕ) : Prop where
  code : ∀ i < 4, ∀ j < 4, z i j < top
  sum : ∀ j < 4, ∑ i ∈ Finset.range 4, V (z i j) ≤ 1 + 0.5 / 10^6
  small : value eps < 1 / 2^126 → (∀ i < 4, ∀ j < 4, V (z i j) ≤ 1.01) ∧ (∀ i < 4, ∃ j < 4, 0.04 ≤ V (z i j)) ∧ ∀ j < 4, ∃ i < 4, 0.17 ≤ V (z i j)

/-- An entry of a fair size makes a line's divisor normal. -/
theorem fair {x : ℕ → ℕ} {E c : ℝ} (hc : 0.04 ≤ c) (hE : E < 1 / 2^126) (h0 : 0 ≤ E) (h : ∃ i < 4, c ≤ V (x i)) :
    E ≤ 0.2501 * ∑ i ∈ Finset.range 4, V (x i) ∧ 1 / 2^126 + 1.5 / 2^149 ≤ E + ∑ i ∈ Finset.range 4, V (x i) := by
  obtain ⟨i, hi, h⟩ := h
  have := Finset.single_le_sum (f := fun i => V (x i)) (fun _ _ => V_nonneg _) (Finset.mem_range.2 hi)
  constructor <;> norm_num at * <;> linarith

theorem columns {eps : ℕ} {x y : ℕ → ℕ → ℕ} (h : ∀ j < 4, Rescale eps [1,2] (fun i => x i j) (fun i => y i j)) (hf : (f32.ex false eps).fin = true) (h0 : 0 ≤ value eps)
    (hx : ∀ i < 4, ∀ j < 4, x i j < top)
    (hs : value eps < 1 / 2^126 → (∀ i < 4, ∀ j < 4, V (x i j) ≤ 1.01) ∧ (∀ i < 4, ∃ j < 4, 0.17 ≤ V (x i j)) ∧
      ∀ j < 4, value eps ≤ 0.2501 * ∑ i ∈ Finset.range 4, V (x i j) ∧ 1 / 2^126 + 1.5 / 2^149 ≤ value eps + ∑ i ∈ Finset.range 4, V (x i j)) : State eps y := by
  have l := fun j (hj : j < 4) => line (.inl ⟨rfl, rfl⟩) (h j hj) hf h0 (fun i hi => hx i hi j hj) fun hE => ⟨fun i hi => (hs hE).1 i hi j hj, (hs hE).2.2 j hj⟩
  refine ⟨fun i hi j hj => (l j hj).1 i hi, fun j hj => (l j hj).2.1, fun hE => ⟨fun i hi j hj => ((l j hj).2.2 hE).1 i hi, fun i hi => ?_, fun j hj => ((l j hj).2.2 hE).2.1⟩⟩
  obtain ⟨j, hj, k⟩ := (hs hE).2.1 i hi
  exact ⟨j, hj, by have := ((l j hj).2.2 hE).2.2 i hi (by norm_num at *; linarith); norm_num at *; linarith⟩

theorem pass {eps : ℕ} {x r y : ℕ → ℕ → ℕ} (h : State eps x) (hr : ∀ i < 4, Rescale eps [2,1] (x i) (r i))
    (hc : ∀ j < 4, Rescale eps [1,2] (fun i => r i j) (fun i => y i j)) (hf : (f32.ex false eps).fin = true) (h0 : 0 ≤ value eps) : State eps y := by
  have l := fun i (hi : i < 4) => line (.inr ⟨rfl, rfl⟩) (hr i hi) hf h0 (h.code i hi) fun hE => ⟨(h.small hE).1 i hi, fair le_rfl hE h0 ((h.small hE).2.1 i hi)⟩
  refine columns hc hf h0 (fun i hi => (l i hi).1) fun hE => ⟨fun i hi => ((l i hi).2.2 hE).1, fun i hi => ((l i hi).2.2 hE).2.1, fun j hj => fair le_rfl hE h0 ?_⟩
  obtain ⟨i, hi, k⟩ := (h.small hE).2.2 j hj
  exact ⟨i, hi, by have := ((l i hi).2.2 hE).2.2 j hj (by norm_num at *; linarith); norm_num at *; linarith⟩

theorem steps_keep {α : Type} {n : ℕ} {x y : α} {step : ℕ → α → α → Prop} (h : Steps n x y step) {P : α → Prop}
    (hs : ∀ i u v, step i u v → P u → P v) (hx : P x) : P y := by
  obtain ⟨z, rfl, rfl, h⟩ := h
  have : ∀ i ≤ n, P (z i) := fun i => Nat.rec (fun _ => hx) (fun i ih hi => hs i _ _ (h i hi) (ih (by omega))) i
  exact this n le_rfl

/-- **Gain.** -/
theorem gain_of {n eps : Nat} {logits out : Nat → Nat → Nat} (_ : 1 ≤ n) (h : Sinkhorn n eps logits out) : Gain eps logits out := by
  intro hf h0 hc
  obtain ⟨seed, first, h1, h2, h3⟩ := h
  have rows := fun i (hi : i < 4) => seed_row (h1 i hi) hf h0
    (hc.imp And.left fun k => ⟨k.1 i hi, k.2 i hi⟩)
  have good : ∀ i < 4, _ := fun i hi => (rows i hi).resolve_left fun ⟨bad, nf⟩ => by
    rcases hc with ⟨-, k, hk, l, hl, hn⟩ | ⟨k, -⟩
    · have all : ∀ i < 4, ∀ j < 4, IsNan (out i j) := by
        refine steps_keep h3 (P := fun z => ∀ i < 4, ∀ j < 4, IsNan (z i j)) ?_ fun i' hi' j hj => rescale_nan (.inl ⟨rfl, rfl⟩) (h2 j hj) hi (bad j hj) i' hi'
        rintro - u v ⟨r, r1, r2⟩ hu i' hi' j hj
        exact rescale_nan (.inl ⟨rfl, rfl⟩) (r2 j hj) hi (rescale_nan (.inr ⟨rfl, rfl⟩) (r1 i hi) hj (hu i hi j hj) j hj) i' hi'
      have := (all k hk l hl).model
      rw [hn] at this; cases this
    · exact nf (k i hi)
  have start : State eps first := by
    refine columns h2 hf h0 (fun i hi => (good i hi).1) fun hE => ⟨fun i hi => ((good i hi).2 hE).1, fun i hi => ?_, fun j hj => ?_⟩
    · obtain ⟨j, hj, k⟩ := ((good i hi).2 hE).2.1
      exact ⟨j, hj, by norm_num at *; linarith⟩
    · have k := fun i hi => ((good i hi).2 hE).2.2 j hj
      have a1 := k 0 (by decide); have a2 := k 1 (by decide); have a3 := k 2 (by decide); have a4 := k 3 (by decide)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      by_cases b : 1677724 / 2^149 ≤ value eps
      · constructor <;> norm_num at * <;> linarith
      · have b1 := a1.2.resolve_left b
        have v2 := V_nonneg (seed 1 j); have v3 := V_nonneg (seed 2 j); have v4 := V_nonneg (seed 3 j)
        clear a1 a2 a3 a4 k rows
        constructor <;> norm_num at * <;> linarith
  have last := steps_keep h3 (P := State eps) (fun _ _ _ ⟨r, r1, r2⟩ hu => pass hu r1 r2 hf h0) start
  intro j hj
  have k := fun i (hi : i < 4) => fin_code (last.code i hi j hj)
  refine ⟨fun i hi => ⟨(k i hi).1, (k i hi).2 ▸ V_nonneg _⟩, ?_⟩
  rw [Finset.sum_congr rfl fun i hi => (k i (Finset.mem_range.1 hi)).2]
  exact last.sum j hj

end Lachesis.MegaMhc.Scaling
