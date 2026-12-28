import Mathlib

/-! # Errors as factors, through alternating divisions

`Off E a b` says that `a` is `b` up to a factor between `exp (-E)` and `exp E`. Dividing the columns of a matrix by their sums plus epsilon cancels each column's own common factor. So a matrix that starts off by a factor in each entry stays off by one factor per entry, which grows only by each division's own rounding, one per row and one per column (`Close.divide`). The new shares are then off by at most `w (1 - w)` times the spread of the factors (`share_gap`), and their sum by at most that factor of what the exact sum misses (`Close.column` gives the factors of one column). -/

namespace Lachesis.MegaMhc.Scaling
open Real

/-- `a` is `b` up to a factor within `exp E` of one. -/
def Off (E a b : ℝ) : Prop := b * exp (-E) ≤ a ∧ a ≤ b * exp E

theorem Off.of_abs {E δ a b : ℝ} (hb : 0 ≤ b) (h : |a - b| ≤ δ * b) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 1000) (hE : 1.002 * δ ≤ E) : Off E a b := by
  have h := abs_le.1 h
  have e1 := add_one_le_exp E
  have e2 : exp (-E) ≤ 1 - δ := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by linarith)]
    refine le_trans ?_ e1
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  constructor <;> nlinarith

theorem Off.abs {E δ a b : ℝ} (hb : 0 ≤ b) (h : Off E a b) (h0 : 0 ≤ E) (h1 : E ≤ 1 / 100) (hδ : 1.02 * E ≤ δ) : |a - b| ≤ δ * b := by
  have e1 := add_one_le_exp (-E)
  have e2 : exp E ≤ 1 + δ := by
    have : exp E ≤ (1 - E)⁻¹ := by
      rw [le_inv_comm₀ (exp_pos _) (by linarith), ← exp_neg]; linarith
    refine this.trans ?_
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  obtain ⟨h2, h3⟩ := h
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

theorem Off.mono {E F a b : ℝ} (hb : 0 ≤ b) (h : Off E a b) (hE : E ≤ F) : Off F a b :=
  ⟨(mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hb).trans h.1, h.2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 hE) hb)⟩

theorem Off.pos {E a b : ℝ} (h : Off E a b) (hb : 0 < b) : 0 < a := lt_of_lt_of_le (by positivity) h.1

theorem Off.symm {E a b : ℝ} (h : Off E a b) : Off E b a := by
  have e : exp E * exp (-E) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  constructor
  · have := mul_le_mul_of_nonneg_right h.2 (exp_pos (-E)).le
    rwa [mul_assoc, e, mul_one] at this
  · have := mul_le_mul_of_nonneg_right h.1 (exp_pos E).le
    rwa [mul_assoc, mul_comm (exp (-E)), e, mul_one] at this

theorem Off.add {E a b a' b' : ℝ} (h : Off E a b) (h' : Off E a' b') : Off E (a + a') (b + b') :=
  ⟨by rw [add_mul]; exact add_le_add h.1 h'.1, by rw [add_mul]; exact add_le_add h.2 h'.2⟩

theorem Off.sum {E : ℝ} {a b : ℕ → ℝ} (h : ∀ i < 4, Off E (a i) (b i)) : Off E (∑ i ∈ Finset.range 4, a i) (∑ i ∈ Finset.range 4, b i) := by
  constructor <;> rw [Finset.sum_mul] <;> exact Finset.sum_le_sum fun i hi => by first | exact (h i (Finset.mem_range.1 hi)).1 | exact (h i (Finset.mem_range.1 hi)).2

theorem Off.mul {E F a b c d : ℝ} (h : Off E a b) (h' : Off F c d) (hb : 0 < b) (hd : 0 < d) : Off (E + F) (a * c) (b * d) := by
  have a0 := (h.pos hb).le; have c0 := (h'.pos hd).le
  constructor
  · rw [neg_add, exp_add, mul_mul_mul_comm]; exact mul_le_mul h.1 h'.1 (by positivity) a0
  · rw [exp_add, mul_mul_mul_comm]; exact mul_le_mul h.2 h'.2 c0 (by positivity)

theorem Off.inv {E a b : ℝ} (h : Off E a b) (hb : 0 < b) : Off E a⁻¹ b⁻¹ := by
  have a0 := h.pos hb
  have k := h.symm
  constructor
  · rw [exp_neg, ← mul_inv]; exact inv_anti₀ a0 h.2
  · have := inv_anti₀ (by positivity) h.1
    rwa [mul_inv, exp_neg, inv_inv] at this

theorem Off.div {E F a b c d : ℝ} (h : Off E a b) (h' : Off F c d) (hb : 0 < b) (hd : 0 < d) : Off (E + F) (a / c) (b / d) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact h.mul (h'.inv hd) hb (by positivity)

theorem Off.trans {E F a b c : ℝ} (h : Off E a b) (h' : Off F b c) : Off (E + F) a c := by
  constructor
  · rw [neg_add, add_comm, exp_add, ← mul_assoc]; exact (mul_le_mul_of_nonneg_right h'.1 (exp_pos _).le).trans h.1
  · rw [add_comm, exp_add, ← mul_assoc]; exact h.2.trans (mul_le_mul_of_nonneg_right h'.2 (exp_pos _).le)

theorem off_exp {E x y : ℝ} (h : |x - y| ≤ E) : Off E (exp x) (exp y) := by
  have h := abs_le.1 h
  constructor <;> rw [← exp_add] <;> exact exp_le_exp.2 (by linarith)

theorem Off.factor {E a b : ℝ} (h : Off E a b) (hb : 0 < b) : ∃ s, |s| ≤ E ∧ a = b * exp s := by
  have a0 := h.pos hb
  refine ⟨log (a / b), abs_le.2 ⟨?_, ?_⟩, by rw [exp_log (by positivity), mul_div_cancel₀ _ hb.ne']⟩
  · rw [le_log_iff_exp_le (by positivity), le_div_iff₀ hb, mul_comm]; exact h.1
  · rw [log_le_iff_le_exp (by positivity), div_le_iff₀ hb, mul_comm]; exact h.2

/-! ## Two matrices -/

/-- `x` is `w` up to a factor within `f` for each entry, and one within `g` for each row and each column. -/
def Close (f g : ℝ) (x w : ℕ → ℕ → ℝ) : Prop :=
  ∃ U W : ℕ → ℝ, (∀ i < 4, |U i| ≤ g) ∧ (∀ j < 4, |W j| ≤ g) ∧ ∀ i < 4, ∀ j < 4, Off f (x i j) (w i j * exp (U i + W j))

theorem Close.flip {f g : ℝ} {x w : ℕ → ℕ → ℝ} (h : Close f g x w) : Close f g (fun i j => x j i) (fun i j => w j i) := by
  obtain ⟨U, W, h1, h2, h3⟩ := h
  exact ⟨W, U, h2, h1, fun i hi j hj => by rw [add_comm]; exact h3 j hj i hi⟩

/-- One column without its own factor. -/
theorem strip {f g e : ℝ} {x w : ℕ → ℕ → ℝ} {U W : ℕ → ℝ} (h1 : ∀ i < 4, |U i| ≤ g) (h2 : ∀ j < 4, |W j| ≤ g)
    (h3 : ∀ i < 4, ∀ j < 4, Off f (x i j) (w i j * exp (U i + W j))) (hw : ∀ i < 4, ∀ j < 4, 0 < w i j) (hf : 0 ≤ f) (he : 0 < e) {j : ℕ} (hj : j < 4) :
    Off (f + g) (e * exp (-W j)) e ∧ ∀ i < 4, Off (f + g) (x i j * exp (-W j)) (w i j) := by
  have k := abs_le.1 (h2 j hj)
  refine ⟨⟨?_, ?_⟩, fun i hi => ?_⟩
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) he.le
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) he.le
  · have u := abs_le.1 (h1 i hi)
    have w0 := hw i hi j hj
    have a : Off f (x i j * exp (-W j)) (w i j * exp (U i)) := by
      obtain ⟨a1, a2⟩ := h3 i hi j hj
      have e1 : exp (U i + W j) * exp (-W j) = exp (U i) := by rw [← exp_add]; congr 1; ring
      have p := (exp_pos (-W j)).le
      constructor
      · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right a1 p); rw [← e1]; ring
      · refine (mul_le_mul_of_nonneg_right a2 p).trans (le_of_eq ?_); rw [← e1]; ring
    exact a.trans ⟨mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) w0.le, mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) w0.le⟩

theorem Close.column {f g e : ℝ} {x w : ℕ → ℕ → ℝ} (h : Close f g x w) (hw : ∀ i < 4, ∀ j < 4, 0 < w i j) (hf : 0 ≤ f) (he : 0 < e) {j : ℕ} (hj : j < 4) :
    ∃ c > 0, Off (f + g) (e * c) e ∧ ∀ i < 4, Off (f + g) (x i j * c) (w i j) :=
  have ⟨_, W, h1, h2, h3⟩ := h
  ⟨exp (-W j), exp_pos _, strip h1 h2 h3 hw hf he hj⟩

/-- **One division of the columns.** -/
theorem Close.divide {f g d k e : ℝ} {x w y : ℕ → ℕ → ℝ} {D : ℕ → ℝ} (h : Close f g x w) (hw : ∀ i < 4, ∀ j < 4, 0 < w i j) (hf : 0 ≤ f) (hd : 0 ≤ d) (he : 0 < e)
    (hD : ∀ j < 4, Off d (D j) (e + ∑ i ∈ Finset.range 4, x i j)) (hy : ∀ i < 4, ∀ j < 4, Off k (y i j) (x i j / D j)) :
    Close (f + k) (f + g + d) y fun i j => w i j / ((∑ i ∈ Finset.range 4, w i j) + e) := by
  obtain ⟨U, W, h1, h2, h3⟩ := h
  have N0 : ∀ j < 4, 0 < (∑ i ∈ Finset.range 4, w i j) + e := fun j hj => add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i hi => (hw i (Finset.mem_range.1 hi) j hj).le) he
  -- the divisor against the exact one, without the column's factor
  have hs : ∀ j < 4, ∃ s, |s| ≤ f + g + d ∧ D j = ((∑ i ∈ Finset.range 4, w i j) + e) * Real.exp (W j) * Real.exp (-s) := fun j hj => by
    obtain ⟨a1, a2⟩ := strip h1 h2 h3 hw hf he hj
    have a := (Off.sum a2).add a1
    rw [← Finset.sum_mul, ← add_mul, add_comm (∑ i ∈ Finset.range 4, x i j) e] at a
    have b : Off (d + (f + g)) (D j * Real.exp (-W j)) ((∑ i ∈ Finset.range 4, w i j) + e) := by
      refine Off.trans ?_ a
      have p := (exp_pos (-W j)).le
      exact ⟨le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (hD j hj).1 p), (mul_le_mul_of_nonneg_right (hD j hj).2 p).trans (le_of_eq (by ring))⟩
    obtain ⟨s, s1, s2⟩ := Off.factor b (N0 j hj)
    refine ⟨-s, by rw [abs_neg]; linarith, ?_⟩
    have e2 : Real.exp (-W j) * Real.exp (W j) = 1 := by rw [← Real.exp_add, neg_add_cancel, exp_zero]
    calc D j = D j * Real.exp (-W j) * Real.exp (W j) := by rw [mul_assoc, e2, mul_one]
      _ = _ := by rw [s2, neg_neg]; ring
  choose! s s1 s2 using hs
  refine ⟨U, s, fun i hi => (h1 i hi).trans (by linarith), s1, fun i hi j hj => ?_⟩
  have D0 : 0 < D j := by rw [s2 j hj]; have := N0 j hj; positivity
  have w0 := hw i hi j hj
  have a : Off f (x i j / D j) (w i j / ((∑ i ∈ Finset.range 4, w i j) + e) * Real.exp (U i + s j)) := by
    have e3 : w i j / ((∑ i ∈ Finset.range 4, w i j) + e) * Real.exp (U i + s j) = w i j * Real.exp (U i + W j) / D j := by
      rw [s2 j hj, eq_div_iff (by have := N0 j hj; positivity), Real.exp_add, Real.exp_add, Real.exp_neg]
      have := (N0 j hj).ne'
      field_simp
    rw [e3]
    obtain ⟨a1, a2⟩ := h3 i hi j hj
    exact ⟨by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right a1 D0.le, by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right a2 D0.le⟩
  rw [add_comm f k]
  exact (hy i hi j hj).trans a

/-! ## A share -/

/-- The share `A / (A + B)` against `w / (w + R)`, where the ratios are within a factor `q`. -/
theorem share_gap {A B w R q : ℝ} (hA : 0 < A) (hB : 0 < B) (hw : 0 < w) (hR : 0 < R) (hq : 1 ≤ q) (h1 : A * R ≤ q * (B * w)) (h2 : B * w ≤ q * (A * R)) :
    |A / (A + B) - w / (w + R)| ≤ w / (w + R) * (1 - w / (w + R)) * (q - 1) := by
  have e1 : A / (A + B) - w / (w + R) = (A * R - B * w) / ((A + B) * (w + R)) := by field_simp; ring
  have e2 : w / (w + R) * (1 - w / (w + R)) * (q - 1) = w * R * (q - 1) * (A + B) / (w + R) / ((A + B) * (w + R)) := by field_simp; ring
  rw [e1, e2, abs_div, abs_of_pos (by positivity : 0 < (A + B) * (w + R))]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have a0 : 0 < A * R := by positivity
  have b0 : 0 < B * w := by positivity
  have e3 : w * R * (q - 1) * (A + B) = (q - 1) * (w * (A * R) + R * (B * w)) := by ring
  rw [e3]
  generalize A * R = a at *
  generalize B * w = b at *
  rcases abs_cases (a - b) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
  · have : (a - b) * w ≤ (q - 1) * a * w := mul_le_mul_of_nonneg_right (by nlinarith) hw.le
    have : (a - b) * R ≤ (q - 1) * b * R := mul_le_mul_of_nonneg_right (by nlinarith) hR.le
    linarith
  · have : -(a - b) * w ≤ (q - 1) * a * w := mul_le_mul_of_nonneg_right (by nlinarith) hw.le
    have : -(a - b) * R ≤ (q - 1) * b * R := mul_le_mul_of_nonneg_right (by nlinarith) hR.le
    linarith

/-- Two numbers within `exp H` of two others, across. -/
theorem Off.across {H A B w R : ℝ} (hA : Off H A w) (hB : Off H B R) (hw : 0 < w) (hR : 0 < R) : A * R ≤ Real.exp (2 * H) * (B * w) := by
  have a := mul_le_mul hA.2 hB.symm.2 hR.le (by positivity)
  refine a.trans (le_of_eq ?_)
  rw [two_mul, Real.exp_add]; ring

end Lachesis.MegaMhc.Scaling
