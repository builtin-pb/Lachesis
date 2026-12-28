import Kernels.MegaMhc.ScaleWord

/-! # One division of a line by its sum

`Rescale` adds the four entries of a line in two rounds of exchanges, adds epsilon and multiplies each entry by an approximate reciprocal of that. When the exact divisor is not below the normal numbers, each new entry is its exact share up to `8.2` half units of relative error (`share`), so the four new entries add up to at most `1 + 0.5 / 10 ^ 6` (`share_sum`), an overflow of the sum included. A NaN among the four makes all four NaN (`rescale_nan`). -/

namespace Lachesis.MegaMhc.Scaling
open Lachesis.Float Lachesis.MegaMoeEightGpus.Near

set_option maxRecDepth 4096
local notation "V" => mag f32

/-! ## Two rounds of exchanges -/

/-- The masks of a row's and of a column's exchanges. -/
def Masks (a b : ℕ) : Prop := (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)

theorem fly {a b : ℕ} {op : Arith} {x t : ℕ → ℕ} (h : Butterfly 4 [a,b] op x t) :
    ∃ u : ℕ → ℕ, (∀ l < 4, FP op [x l, x (l ^^^ a)] (u l)) ∧ ∀ l < 4, FP op [u l, u (l ^^^ b)] (t l) := by
  obtain ⟨z, h0, h2, hs⟩ := h
  exact ⟨z 1, by simpa [h0] using hs 0 (by simp), by have := hs 1 (by simp); rw [show z (1+1) = t from h2] at this; simpa using this⟩

theorem Masks.lt {a b : ℕ} (h : Masks a b) {l : ℕ} (hl : l < 4) : l ^^^ a < 4 ∧ l ^^^ b < 4 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases l <;> decide

/-- A lane's two rounds meet all four entries. -/
theorem Masks.cover {a b : ℕ} (h : Masks a b) {l : ℕ} (hl : l < 4) (f : ℕ → ℝ) :
    f l + f (l ^^^ a) + (f (l ^^^ b) + f ((l ^^^ b) ^^^ a)) = ∑ i ∈ Finset.range 4, f i := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases l <;> simp <;> ring

theorem Masks.meets {a b : ℕ} (h : Masks a b) {l i : ℕ} (hl : l < 4) (hi : i < 4) :
    i = l ∨ i = l ^^^ a ∨ i = l ^^^ b ∨ i = (l ^^^ b) ^^^ a := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases l <;> interval_cases i <;> decide

/-! ## NaNs -/

def IsNan (w : ℕ) : Prop := f32.ex false w = .nan false

theorem IsNan.model {w : ℕ} (h : IsNan w) : (f32.model w).isNaN = true := by
  unfold IsNan Fmt.ex Fmt.decode at h
  by_contra hn
  simp only [Bool.not_eq_true] at hn
  simp only [hn] at h
  split at h <;> simp at h

theorem IsNan.of {w : ℕ} (h : (f32.model w).isNaN = true) : IsNan w := by
  unfold IsNan Fmt.ex Fmt.decode; simp [h]

theorem nan_of {o : Arith} {xs : List ℕ} {w : ℕ} (g : FP o xs w) (h : o.eval .rn (xs.map (f32.ex false)) = .nan false) : IsNan w :=
  .of ((AluOp.gives_flt_none (o := o) (m := .rn) (sat := false) (by simp only [Bool.false_eq_true, ite_false]; rw [h]; rfl)).1 g).2

theorem nan_add {x y w : ℕ} (g : FP .add [x,y] w) (h : IsNan x ∨ IsNan y) : IsNan w := nan_of g (by
  simp only [List.map_cons, List.map_nil, Arith.eval]
  rcases h with h | h <;> rw [show f32.ex false _ = _ from h]
  · rfl
  · cases f32.ex false x <;> rfl)

theorem nan_mul {x y w : ℕ} (g : FP .mul [x,y] w) (h : IsNan x ∨ IsNan y) : IsNan w := nan_of g (by
  simp only [List.map_cons, List.map_nil, Arith.eval]
  rcases h with h | h <;> rw [show f32.ex false _ = _ from h]
  · rfl
  · cases f32.ex false x <;> rfl)

theorem nan_fly {a b : ℕ} (hm : Masks a b) {x t : ℕ → ℕ} (h : Butterfly 4 [a,b] .add x t) {i : ℕ} (hi : i < 4)
    (hn : IsNan (x i)) : ∀ l < 4, IsNan (t l) := fun l hl => by
  obtain ⟨u, h1, h2⟩ := fly h
  have g1 := h1 l hl
  have g2 := h1 _ (hm.lt hl).2
  refine nan_add (h2 l hl) ?_
  rcases hm.meets hl hi with rfl | rfl | rfl | rfl
  exacts [.inl (nan_add g1 (.inl hn)), .inl (nan_add g1 (.inr hn)), .inr (nan_add g2 (.inl hn)), .inr (nan_add g2 (.inr hn))]

theorem nan_approx {f : Fn} (hf : f = .rcp ∨ f = .ex2) {ftz : Bool} {x w : ℕ} (h : Float.Holds f ftz [x] w) (hn : IsNan x) : IsNan w := by
  have he : f32.ex ftz x = .nan false := by
    have := hn.model
    unfold Fmt.ex Fmt.decode; simp [this]
  simp only [Float.Holds, List.map_cons, List.map_nil, he] at h
  rcases hf with rfl | rfl <;> exact .of h.2

theorem rescale_nan {a b eps : ℕ} (hm : Masks a b) {x y : ℕ → ℕ} (h : Rescale eps [a,b] x y) {i : ℕ} (hi : i < 4)
    (hn : IsNan (x i)) : ∀ l < 4, IsNan (y l) := fun l hl => by
  obtain ⟨t, h1, h2⟩ := h
  obtain ⟨d, r, h3, h4, h5⟩ := h2 l hl
  exact nan_mul h5 (.inr (nan_approx (.inl rfl) h4 (nan_add h3 (.inr (nan_fly hm h1 hi hn l hl)))))

/-! ## The divisor -/

theorem half_le {X K : ℝ} (h : X ≤ K) (hK : 1 / 2^126 ≤ K) : half X ≤ K / 2^24 :=
  max_le (by gcongr) (by norm_num at *; linarith)

/-- A lane's sum, with the two partial sums' errors. -/
theorem total_code {a b : ℕ} (hm : Masks a b) {x t : ℕ → ℕ} (h : Butterfly 4 [a,b] .add x t) (hx : ∀ i < 4, x i < top) {l : ℕ} (hl : l < 4) :
    let S := ∑ i ∈ Finset.range 4, V (x i)
    t l ≤ top ∧ (t l = top → 2^126 ≤ S) ∧ (t l ≠ top → ∀ K, S ≤ K → 1 / 2^126 ≤ K → |V (t l) - S| ≤ 3.0001 * (K / 2^24)) ∧
      (t l ≠ top → (∀ i < 4, 1 / 2^126 ≤ V (x i)) → |V (t l) - S| ≤ 2.0001 * (S / 2^24)) := by
  obtain ⟨u, h1, h2⟩ := fly h
  have m1 := hm.lt hl
  have m2 := hm.lt m1.2
  obtain ⟨p0, p1, p2⟩ := add_code (h1 l hl) (hx _ hl).le (hx _ m1.1).le
  obtain ⟨q0, q1, q2⟩ := add_code (h1 _ m1.2) (hx _ m1.2).le (hx _ m2.1).le
  obtain ⟨r0, r1, r2⟩ := add_code (h2 l hl) p0 q0
  dsimp only
  rw [← hm.cover hl fun i => V (x i)]
  have low1 : (∀ i < 4, 1 / 2^126 ≤ V (x i)) → 1 / 2^126 ≤ V (x l) + V (x (l ^^^ a)) := fun h =>
    (h _ hl).trans (le_add_of_nonneg_right (V_nonneg _))
  have low2 : (∀ i < 4, 1 / 2^126 ≤ V (x i)) → 1 / 2^126 ≤ V (x (l ^^^ b)) + V (x ((l ^^^ b) ^^^ a)) := fun h =>
    (h _ m1.2).trans (le_add_of_nonneg_right (V_nonneg _))
  have s1 := add_nonneg (V_nonneg (x l)) (V_nonneg (x (l ^^^ a)))
  have s2 := add_nonneg (V_nonneg (x (l ^^^ b))) (V_nonneg (x ((l ^^^ b) ^^^ a)))
  generalize V (x l) + V (x (l ^^^ a)) = A at *
  generalize V (x (l ^^^ b)) + V (x ((l ^^^ b) ^^^ a)) = B at *
  have err : t l ≠ top → |V (t l) - (A + B)| ≤ half A + half B + half (A + half A + (B + half B)) := fun h => by
    obtain ⟨h3, h4, h5⟩ := r1 h
    have e1 := abs_le.1 (p1 h3.ne).2.2
    have e2 := abs_le.1 (q1 h4.ne).2.2
    have e3 := abs_le.1 h5
    have := half_mono (show V (u l) + V (u (l ^^^ b)) ≤ A + half A + (B + half B) by linarith)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨r0, fun h => ?_, fun h K hK hn => (err h).trans ?_, fun h hn => (err h).trans ?_⟩
  · by_contra! hS
    have k1 := half_le (X := A) (K := 2^126) (by linarith) (by norm_num)
    have k2 := half_le (X := B) (K := 2^126) (by linarith) (by norm_num)
    have n1 : u l ≠ top := fun h => by have := p2 h; norm_num at *; linarith
    have n2 : u (l ^^^ b) ≠ top := fun h => by have := q2 h; norm_num at *; linarith
    have e1 := abs_le.1 (p1 n1).2.2
    have e2 := abs_le.1 (q1 n2).2.2
    have k3 := half_le (X := V (u l) + V (u (l ^^^ b))) (K := 2^127) (by norm_num at *; linarith) (by norm_num)
    have := r2 h
    norm_num at *; linarith
  · have k1 := half_le (X := A) (by linarith) hn
    have k2 := half_le (X := B) (by linarith) hn
    have k3 := half_le (X := A + half A + (B + half B)) (K := 1.00001 * K) (by linarith) (by linarith [show (0:ℝ) < 1/2^126 by positivity])
    linarith
  · have k1 := half_le (X := A) le_rfl (low1 hn)
    have k2 := half_le (X := B) le_rfl (low2 hn)
    have k3 := half_le (X := A + half A + (B + half B)) (K := 1.000001 * (A + B)) (by linarith) (by linarith [low1 hn, show (0:ℝ) < 1/2^126 by positivity])
    linarith

/-- **The divisor**: with `T` the exact sum of epsilon and the entries, a sum that is not below the normal numbers (or an epsilon that is not) gives a normal divisor within four half units of `T`, or infinity. -/
theorem divisor {a b eps d : ℕ} (hm : Masks a b) {x t : ℕ → ℕ} (h : Butterfly 4 [a,b] .add x t) (hx : ∀ i < 4, x i < top) {l : ℕ} (hl : l < 4)
    (hf : (f32.ex false eps).fin = true) (h0 : 0 ≤ value eps) (g : FP .add [eps, t l] d) {T : ℝ} (hT : value eps + ∑ i ∈ Finset.range 4, V (x i) = T)
    (hn : 1 / 2^126 ≤ value eps ∨ 1 / 2^126 + 1.5 / 2^149 ≤ T) :
    d ≤ top ∧ 2^23 ≤ d ∧ (d = top → 2^124 ≤ T) ∧ (d < top → |V d - T| ≤ 4.0002 * (T / 2^24)) ∧
      (d < top → (∀ i < 4, 1 / 2^126 ≤ V (x i)) → |V d - T| ≤ 3.0002 * (T / 2^24)) := by
  obtain ⟨t0, t1, t2, t3⟩ := total_code hm h hx hl
  have S0 : 0 ≤ ∑ i ∈ Finset.range 4, V (x i) := Finset.sum_nonneg fun _ _ => V_nonneg _
  generalize ∑ i ∈ Finset.range 4, V (x i) = S at *
  generalize hE : value eps = E at *
  have Tn : 1 / 2^126 ≤ T := by rcases hn with h | h <;> [linarith; linarith [show (0:ℝ) < 1.5 / 2^149 by positivity]]
  have p : (0:ℝ) < 1 / 2^126 := by positivity
  by_cases ht : t l = top
  · have hd : d = top := by
      refine flt_word ?_ g
      obtain ⟨s, n, q, he⟩ := numbered hf
      simp only [List.map_cons, List.map_nil, Arith.eval, ht, ex_top, he]
      exact show f32.round .rn false false (.inf false) = some top by decide +kernel
    subst hd
    exact ⟨le_rfl, by decide, fun _ => by have := t1 ht; norm_num at *; linarith, fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  · obtain ⟨f1, v1⟩ := fin_code (lt_of_le_of_ne t0 ht)
    have e1 := abs_le.1 (t2 ht T (by linarith) Tn)
    have T1 : 0 < T := by linarith
    have pos : 0 < E + V (t l) := by
      have := V_nonneg (t l)
      rcases hn with h | h
      · linarith
      · linarith
    obtain ⟨d0, d1, d2⟩ := add_fin g hf f1 (.inr (by rw [hE, v1]; exact pos))
    rw [hE, v1] at d1 d2
    have k := half_le (X := E + V (t l)) (K := 1.000001 * T) (by linarith) (by linarith)
    have dn : d ≠ top → 2^23 ≤ d := fun h => by
      have e2 := abs_le.1 (d2 h)
      by_contra! hc
      have := V_mono (Nat.le_sub_one_of_lt hc)
      rw [mag_least.2.2.1] at this
      rcases hn with h | h
      · have : half (E + V (t l)) ≤ (E + V (t l)) / 2^24 := half_le le_rfl (h.trans (le_add_of_nonneg_right (V_nonneg _)))
        have := V_nonneg (t l)
        norm_num at *; linarith
      · norm_num at *; linarith
    refine ⟨d0, by by_cases h : d = top <;> [(rw [h]; decide); exact dn h], fun h => ?_, fun h => ?_, fun h hv => ?_⟩
    · have := d1 h; norm_num at *; linarith
    · have e2 := abs_le.1 (d2 h.ne)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have e2 := abs_le.1 (d2 h.ne)
      have e3 := abs_le.1 (t3 ht hv)
      have : S / 2^24 ≤ T / 2^24 := by gcongr; linarith
      exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## The new entries -/

/-- **Each new entry is its exact share** `x / T`, up to 8.2 half units and the least subnormal's half; the lower side where the sum has an ordinary size. -/
theorem share {a b eps : ℕ} (hm : Masks a b) {x y : ℕ → ℕ} (h : Rescale eps [a,b] x y) (hx : ∀ i < 4, x i < top)
    (hf : (f32.ex false eps).fin = true) (h0 : 0 ≤ value eps) {T : ℝ} (hT : value eps + ∑ i ∈ Finset.range 4, V (x i) = T)
    (hn : 1 / 2^126 ≤ value eps ∨ 1 / 2^126 + 1.5 / 2^149 ≤ T) :
    ∀ i < 4, y i < top ∧ V (y i) ≤ V (x i) / T * (1 + 8.2 / 2^24) + 1 / 2^150 ∧
      (T ≤ 2^90 → V (x i) / T * (1 - 8.2 / 2^24) - 1 / 2^150 ≤ V (y i)) := fun i hi => by
  obtain ⟨t, h1, h2⟩ := h
  obtain ⟨d, r, h3, h4, h5⟩ := h2 i hi
  obtain ⟨d0, d1, d2, d3, -⟩ := divisor hm h1 hx hi hf h0 h3 hT hn
  obtain ⟨r0, r1, r2⟩ := rcp_code h4 d0 d1
  have xT : V (x i) ≤ T := by
    rw [← hT]
    exact (Finset.single_le_sum (f := fun i => V (x i)) (fun _ _ => V_nonneg _) (Finset.mem_range.2 hi)).trans (le_add_of_nonneg_left h0)
  have T1 : 0 < T := by rcases hn with h | h <;> [skip; exact lt_of_lt_of_le (by positivity) h]
                        rw [← hT]; exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by positivity) h) (Finset.sum_nonneg fun _ _ => V_nonneg _)
  have x0 := V_nonneg (x i)
  have q0 : 0 ≤ V (x i) / T := by positivity
  have q1 : V (x i) / T ≤ 1 := (div_le_one T1).2 xT
  rcases Nat.lt_or_eq_of_le d0 with hd | hd
  · obtain ⟨r3, r4⟩ := r2 hd
    have d3 := abs_le.1 (d3 hd)
    have D0 : 0 < V d := lt_of_lt_of_le (by positivity) (V_normal ▸ V_mono d1)
    -- the reciprocal against the exact one
    have i1 : (V d)⁻¹ ≤ T⁻¹ * (1 + 4.001 / 2^24) := by
      rw [inv_le_iff_one_le_mul₀ D0, mul_assoc, inv_mul_eq_div, one_le_div T1]
      nlinarith
    have i2 : T⁻¹ * (1 - 4.001 / 2^24) ≤ (V d)⁻¹ := by
      rw [le_inv_comm₀ (by positivity) D0, mul_inv, inv_inv, ← div_eq_mul_inv, le_div_iff₀ (by norm_num)]
      nlinarith
    have T0 : 0 < T⁻¹ := by positivity
    have r5 : V r ≤ T⁻¹ * (1 + 7.02 / 2^24) := by nlinarith
    have m1 : V (x i) * V r ≤ V (x i) / T * (1 + 7.02 / 2^24) := by
      rw [div_eq_mul_inv, mul_assoc]; exact mul_le_mul_of_nonneg_left r5 x0
    have m0 : 0 ≤ V (x i) * V r := mul_nonneg x0 (V_nonneg _)
    obtain ⟨y0, y1, -⟩ := mul_code h5 (hx i hi) r0 (m1.trans (by nlinarith))
    have y1 := abs_le.1 y1
    have hh : half (V (x i) * V r) ≤ V (x i) * V r / 2^24 + 1/2^150 := max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
    refine ⟨y0, by linarith, fun h => ?_⟩
    have r6 : T⁻¹ * (1 - 7.02 / 2^24) ≤ V r := by
      have := r4 (by norm_num at *; linarith)
      nlinarith
    have m2 : V (x i) / T * (1 - 7.02 / 2^24) ≤ V (x i) * V r := by
      rw [div_eq_mul_inv, mul_assoc]; exact mul_le_mul_of_nonneg_left r6 x0
    linarith
  · have e := r1 hd
    subst e
    obtain ⟨y0, -, y1⟩ := mul_code h5 (hx i hi) r0 (by rw [V_zero]; norm_num)
    rw [y1 (by rw [V_zero, mul_zero]), V_zero]
    refine ⟨by decide, by positivity, fun h => absurd (d2 hd) (by norm_num at *; linarith)⟩

/-- **The four new entries add up to at most one**, up to the allowance. -/
theorem share_sum {a b eps : ℕ} (hm : Masks a b) {x y : ℕ → ℕ} (h : Rescale eps [a,b] x y) (hx : ∀ i < 4, x i < top)
    (hf : (f32.ex false eps).fin = true) (h0 : 0 ≤ value eps) {T : ℝ} (hT : value eps + ∑ i ∈ Finset.range 4, V (x i) = T)
    (hn : 1 / 2^126 ≤ value eps ∨ 1 / 2^126 + 1.5 / 2^149 ≤ T) :
    ∑ i ∈ Finset.range 4, V (y i) ≤ 1 + 0.5 / 10^6 := by
  have hs := share hm h hx hf h0 hT hn
  have S0 : 0 ≤ ∑ i ∈ Finset.range 4, V (x i) := Finset.sum_nonneg fun _ _ => V_nonneg _
  have T1 : 0 < T := by
    rcases hn with h | h
    · rw [← hT]; exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by positivity) h) S0
    · exact lt_of_lt_of_le (by positivity) h
  have k := Finset.sum_le_sum fun i hi => (hs i (Finset.mem_range.1 hi)).2.1
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_const, Finset.card_range] at k
  have : (∑ i ∈ Finset.range 4, V (x i)) / T ≤ 1 := (div_le_one T1).2 (by linarith)
  norm_num at *; linarith

end Lachesis.MegaMhc.Scaling
