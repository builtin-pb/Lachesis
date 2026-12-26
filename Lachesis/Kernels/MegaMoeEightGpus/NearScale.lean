import Kernels.MegaMoeEightGpus.NearActivated

/-! # The bound: 32 numbers in FP8 with one scale -/

namespace Lachesis.MegaMoeEightGpus.Near
open Lachesis.Float
open Lachesis.MegaMoeEightGpus.Work (value size scale)

set_option maxRecDepth 4096

/-- **The largest magnitude**: a code that no number's exceeds and one attains. -/
theorem largest {as : List ℕ} {m : ℕ} (h : Largest as m) (hw : ∀ a ∈ as, ∃ s c, Word f32 a s c) : Word f32 m false m ∧ (∀ a ∈ as, |value f32 a| ≤ mag f32 m) ∧ (m = 0 ∨ ∃ a ∈ as, mag f32 m = |value f32 a|) := by
  induction h with
  | nil => exact ⟨⟨by decide, by decide⟩, nofun, .inl rfl⟩
  | @cons a as m b v h1 h2 h3 ih =>
    obtain ⟨w, le, at_⟩ := ih fun a ha => hw a (.tail _ ha)
    obtain ⟨s, c, wa⟩ := hw a (.head _)
    obtain ⟨rfl, wb⟩ := magnitude o32 h2 wa
    have va := wa.abs o32
    have pos : ∀ {x}, Word f32 x false x → value f32 x = mag f32 x := fun w => by rw [w.value o32]; simp
    have := picks o32 h3 w wb
    rw [pos w, pos wb] at this
    simp only [ite_true] at this
    rcases this with ⟨rfl, g⟩ | ⟨rfl, g⟩
    · refine ⟨w, fun x hx => ?_, at_.imp id fun ⟨x, h4, h5⟩ => ⟨x, .tail _ h4, h5⟩⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [va]; exact g
      · exact le x hx
    · refine ⟨wb, fun x hx => ?_, .inr ⟨a, .head _, va.symm⟩⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact va.le
      · exact (le x hx).trans g

theorem mag_normal {e f : ℕ} (he : 1 ≤ e) (hf : f < 2 ^ 23) : mag f32 (e * 2 ^ 23 + f) = (2 ^ 23 + f : ℕ) * 2 ^ ((e : ℤ) - 150) := by
  unfold mag sig last
  change (((if (e * 2 ^ 23 + f) / 2 ^ 23 = 0 then 0 else 2 ^ 23) + (e * 2 ^ 23 + f) % 2 ^ 23 : ℕ) : ℝ) * 2 ^ (((max ((e * 2 ^ 23 + f) / 2 ^ 23) 1 : ℕ) : ℤ) - (127 : ℕ) - (23 : ℕ)) = _
  rw [show (e * 2 ^ 23 + f) / 2 ^ 23 = e by omega, show (e * 2 ^ 23 + f) % 2 ^ 23 = f by omega, ite_eq_right (by omega), max_eq_left he]
  congr 2; push_cast; ring

/-- **The scale fits**: it brings the largest to 448 or below, and no smaller one would, but for the least scale. -/
theorem scale_fits {m : ℕ} (hm : m ≤ f32.maxFin) (hb : mag f32 m ≤ 2 ^ 28) : 105 ≤ scaleOf m ∧ scaleOf m ≤ 200 ∧ mag f32 m ≤ 448 * scale (scaleOf m) ∧ (scaleOf m = 105 ∨ 224 * scale (scaleOf m) ≤ mag f32 m) := by
  change m ≤ 2139095039 at hm
  have hm2 : m ≤ 155 * 2 ^ 23 := by
    by_contra! h
    have := mag_strict f32 h
    have e := mag_normal (e := 155) (f := 0) (by decide) (by decide)
    rw [Nat.add_zero, Nat.add_zero] at e
    rw [e] at this; norm_num at this hb; linarith
  unfold scaleOf
  rw [Nat.mod_eq_of_lt (by omega)]
  obtain ⟨t, ht⟩ : ∃ t, (m + (2 ^ 23 - 1) - 0x600000) / 2 ^ 23 = t := ⟨_, rfl⟩
  rw [ht]
  have t1 : m ≤ t * 2 ^ 23 + 0x600000 := by omega
  have t2 : t ≤ 156 := by omega
  obtain ⟨e, he⟩ : ∃ e, max t 113 = e := ⟨_, rfl⟩
  rw [he]
  have e1 : 113 ≤ e ∧ e ≤ 156 ∧ t ≤ e := by omega
  have t3 : m ≤ e * 2 ^ 23 + 0x600000 := t1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ e1.2.2) _)
  have sc : ∀ k : ℕ, 8 ≤ k → scale (k - 8) = 2 ^ ((k : ℤ) - 135) := fun k hk => by unfold scale; congr 1; push_cast [hk]; ring
  refine ⟨by omega, by omega, ?_, ?_⟩
  · refine ((mag_strict f32).monotone t3).trans (le_of_eq ?_)
    rw [mag_normal (by omega) (by omega), sc e (by omega), show (e : ℤ) - 135 = ((e : ℤ) - 150) + 15 by ring, zpow_add₀ two_ne_zero]
    norm_num; ring
  · by_cases h : e = 113
    · exact .inl (by rw [h])
    · obtain rfl : t = e := by omega
      refine .inr (le_trans (le_of_eq ?_) ((mag_strict f32).monotone (show (t - 1) * 2 ^ 23 + 0x600000 ≤ m by omega)))
      rw [mag_normal (by omega) (by omega), sc t (by omega), show (((t - 1 : ℕ) : ℤ) - 150) = ((t : ℤ) - 135) + -16 by push_cast [show 1 ≤ t by omega]; ring, zpow_add₀ two_ne_zero]
      norm_num; ring

/-- What the kernel multiplies by: the scale's inverse. -/
theorem factor_word {s : ℕ} (h1 : 105 ≤ s) (h2 : s ≤ 200) : (f32.ex false (2 ^ 23 * (254 - s))).fin = true ∧ value f32 (2 ^ 23 * (254 - s)) = 1 / scale s := by
  have w : Word f32 (2 ^ 23 * (254 - s)) false ((254 - s) * 2 ^ 23 + 0) := ⟨by change _ ≤ 2139095039; omega, by rw [show f32.sign false = 0 from rfl]; ring⟩
  refine ⟨w.fin o32, ?_⟩
  rw [w.value o32, mag_normal (by omega) (by omega)]
  unfold scale
  rw [one_div, ← zpow_neg, show ((254 - s : ℕ) : ℤ) - 150 = -((s : ℤ) - 127) + (-23 : ℤ) by push_cast [show s ≤ 254 by omega]; ring, zpow_add₀ two_ne_zero]
  norm_num; ring

/-- **The errors of one number in FP8**: `A` before the scale `σ`, near `μ`; `y` its quotient, rounded; `z` that in FP8. -/
theorem fp8_near {μ o M A σ y z : ℝ} (o0 : 0 ≤ o) (hM : |μ| + o ≤ M) (near : |A - μ| ≤ o + 1 / 2 ^ 128) (σ0 : 0 < σ) (tight : σ = 1 / 2 ^ 22 ∨ 224 * σ ≤ M + 1 / 2 ^ 128) (eb : |y - A * (1 / σ)| ≤ |A * (1 / σ)| / 2 ^ 24 + 1 / 2 ^ 150)
    (ze : |z - y| ≤ max (|y| / 16) (1 / 2 ^ 10)) (zl : |z - y| ≤ |y|) : |z * σ - μ| ≤ |μ| / 16 + 17 / 16 * o + M / 2 ^ 17 + 1 / 2 ^ 32 ∧ σ / 64 ≤ M / 2 ^ 13 + 1 / 2 ^ 28 := by
  have hn : |A| ≤ |μ| + o + 1 / 2 ^ 128 := by have := abs_sub_abs_le_abs_sub A μ; linarith
  have hA : |A * (1 / σ)| * σ = |A| := by rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / σ)]; field_simp
  -- in units of the numbers themselves
  have eb' : |y * σ - A| ≤ |A| / 2 ^ 24 + σ / 2 ^ 150 := by
    have := mul_le_mul_of_nonneg_right eb σ0.le
    have e : |y - A * (1 / σ)| * σ = |y * σ - A| := by
      nth_rw 2 [← abs_of_pos σ0]; rw [← abs_mul, sub_mul, show A * (1 / σ) * σ = A by field_simp]
    rw [e, add_mul, div_mul_eq_mul_div, hA] at this
    linarith
  have hy : |y| * σ ≤ |A| * (1 + 1 / 2 ^ 24) + σ / 2 ^ 150 := by
    have := abs_sub_abs_le_abs_sub (y * σ) A; rw [abs_mul, abs_of_pos σ0] at this; linarith
  have move : |z * σ - μ| ≤ |z - y| * σ + |A| / 2 ^ 24 + σ / 2 ^ 150 + o + 1 / 2 ^ 128 := by
    rw [show z * σ - μ = (z - y) * σ + ((y * σ - A) + (A - μ)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos σ0]
    have := abs_add_le (y * σ - A) (A - μ)
    linarith
  have μ0 := abs_nonneg μ
  clear eb' eb near hA
  have a0 := abs_nonneg A
  generalize |A| = a at *
  generalize |μ| = m at *
  generalize |z * σ - μ| = r at *
  generalize |z - y| = d at *
  generalize |y| = v at *
  constructor
  · refine move.trans ?_
    rcases le_total (v / 16) (1 / 2 ^ 10) with c | c
    · rw [max_eq_right c] at ze
      rcases tight with rfl | e
      · by_cases c2 : v ≤ 1 / 2 ^ 11
        · norm_num at *; linarith
        · push Not at c2; norm_num at *; linarith
      · have e1 := mul_le_mul_of_nonneg_right ze σ0.le
        norm_num at *; linarith
    · rw [max_eq_left c] at ze
      have e1 := mul_le_mul_of_nonneg_right ze σ0.le
      rw [div_mul_eq_mul_div] at e1
      have hσ : σ ≤ 1 / 2 ^ 22 + (M + 1 / 2 ^ 128) / 224 := by
        rcases tight with rfl | e
        · exact le_add_of_nonneg_right (by have : 0 ≤ M := by linarith
                                           positivity)
        · norm_num at *; linarith
      norm_num at *; linarith
  · rcases tight with rfl | e
    · norm_num at *; linarith
    · norm_num at *; linarith

/-- **32 numbers in FP8**: near what they should be, `μ`, if before the scale each was within `o` of it; and their sizes for the second product. `M` is what none of the 32 exceeds. -/
theorem inner_near {g u z : List ℕ} {w s : ℕ} (h : Inner g u w z s) {μ o : ℕ → ℝ} {M : ℝ} (acts : ∀ i < 32, ∀ a, Activated (g.getD i 0) (u.getD i 0) w a → (∃ s c, Word f32 a s c) ∧ |value f32 a| ≤ 2 ^ 28 ∧ |value f32 a - μ i| ≤ o i + 1 / 2 ^ 128)
    (o0 : ∀ i < 32, 0 ≤ o i) (hM : ∀ i < 32, |μ i| + o i ≤ M) :
    s < 255 ∧ ∀ i < 32, (e4m3.ex false (z.getD i 0)).fin = true ∧ |value e4m3 (z.getD i 0) * scale s - μ i| ≤ |μ i| / 16 + 17 / 16 * o i + M / 2 ^ 17 + 1 / 2 ^ 32 ∧
      size e4m3 (z.getD i 0) * scale s ≤ |μ i| + (|μ i| / 16 + 17 / 16 * o i + M / 2 ^ 17 + 1 / 2 ^ 32) + M / 2 ^ 13 + 1 / 2 ^ 28 := by
  obtain ⟨as, m, len, hact, hl, rfl, -, hz⟩ := h
  have M0 : 0 ≤ M := (add_nonneg (abs_nonneg _) (o0 0 (by decide))).trans (hM 0 (by decide))
  have mem : ∀ a ∈ as, ∃ i < 32, a = as.getD i 0 := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    exact ⟨i, by omega, by simp [List.getD_eq_getElem?_getD, hi]⟩
  have facts := fun i hi => acts i hi _ (hact i hi)
  have bound : ∀ i < 32, |value f32 (as.getD i 0)| ≤ |μ i| + o i + 1 / 2 ^ 128 := fun i hi => by
    have := abs_sub_abs_le_abs_sub (value f32 (as.getD i 0)) (μ i); have := (facts i hi).2.2; linarith
  obtain ⟨wm, top, att⟩ := largest hl fun a ha => by obtain ⟨i, hi, e⟩ := mem a ha; rw [e]; exact (facts i hi).1
  have m28 : mag f32 m ≤ 2 ^ 28 := by
    rcases att with rfl | ⟨a, ha, e⟩
    · rw [show mag f32 0 = 0 by unfold mag sig; simp]; positivity
    · obtain ⟨i, hi, e'⟩ := mem a ha; rw [e, e']; exact (facts i hi).2.1
  have mM : mag f32 m ≤ M + 1 / 2 ^ 128 := by
    rcases att with rfl | ⟨a, ha, e⟩
    · rw [show mag f32 0 = 0 by unfold mag sig; simp]; positivity
    · obtain ⟨i, hi, e'⟩ := mem a ha; rw [e, e']; have := bound i hi; have := hM i hi; linarith
  obtain ⟨s1, s2, fit, tight⟩ := scale_fits wm.1 m28
  refine ⟨by omega, fun i hi => ?_⟩
  obtain ⟨b, hb, hfp⟩ := hz i hi
  obtain ⟨⟨sa, ca, wa⟩, -, near⟩ := facts i hi
  have ha := top _ (show as.getD i 0 ∈ as by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _)
  obtain ⟨ff, fv⟩ := factor_word s1 s2
  have σ0 : 0 < scale (scaleOf m) := by unfold scale; positivity
  have least : scaleOf m = 105 → scale (scaleOf m) = 1 / 2 ^ 22 := fun e => by rw [e]; unfold scale; norm_num
  have hA' : |value f32 (as.getD i 0) * (1 / scale (scaleOf m))| ≤ 448 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / scale (scaleOf m)), mul_one_div, div_le_iff₀ σ0]; exact ha.trans fit
  obtain ⟨sb, cb, wb, eb⟩ := times hb (wa.fin o32) ff (by rw [fv]; exact hA'.trans (by norm_num))
  rw [fv] at eb
  obtain ⟨zf, ze, zl⟩ := fp8 hfp (wb.fin o32) (by
    have := abs_sub_abs_le_abs_sub (value f32 b) (value f32 (as.getD i 0) * (1 / scale (scaleOf m))); norm_num at this eb hA' ⊢; linarith)
  obtain ⟨err, small⟩ := fp8_near (o0 i hi) (hM i hi) near σ0 (tight.imp least fun e => e.trans mM) eb ze zl
  refine ⟨zf, err, ?_⟩
  have e0 := (abs_nonneg _).trans err
  have d := abs_sub_abs_le_abs_sub (value e4m3 (z.getD i 0) * scale (scaleOf m)) (μ i)
  rw [abs_mul, abs_of_pos σ0] at d
  have c1 : (0 : ℝ) < 1 / 2 ^ 28 := by positivity
  have m13 : 0 ≤ M / 2 ^ 13 := by positivity
  have μ0 := abs_nonneg (μ i)
  unfold size
  split
  · rw [zero_mul]; linarith
  · rw [ite_eq_left rfl, max_mul_of_nonneg _ _ σ0.le]
    exact max_le (by linarith) (by norm_num at small ⊢; linarith)
end Lachesis.MegaMoeEightGpus.Near
