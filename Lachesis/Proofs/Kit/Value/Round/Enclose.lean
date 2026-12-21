import Proofs.Kit.Value.Round.Nearest

/-! # Nearest rounding of a real enclosed by rational endpoints

The endpoints in Rounds are unrestricted. Monotonicity of the encoded
magnitude allows us to intersect the enclosure with the safe range
before applying the single-rounding estimate on each side.
-/

namespace Lachesis.Float

/-- If both endpoints round to one FP32 word, so does any rational between them. -/
theorem f32_round_between {a b x : ℚ} {c : Nat}
    (ha : f32.round .rn false false (ofRat a) = some c)
    (hb : f32.round .rn false false (ofRat b) = some c)
    (hx : a ≤ x) (hy : x ≤ b) : f32.round .rn false false (ofRat x) = some c := by
  let m := fun q : ℚ => min (if q.num.natAbs = 0 then 0 else
    f32.mag .rn (decide (q < 0)) false q.num.natAbs q.den 0) 0x7f800000
  have hm (u v : ℚ) (h : |u| ≤ |v|) : m u ≤ m v :=
    min_le_min_right _ (magq_mono u v _ _ h)
  have hround (q : ℚ) : f32.round .rn false false (ofRat q) =
      some ((if q < 0 then 2^31 else 0) + m q) := by
    unfold m ofRat
    simp only [Fmt.round, show f32.low = 0 from rfl, pow_zero, mul_one, Option.map_id']
    generalize (if q.num.natAbs = 0 then 0 else
      f32.mag .rn (decide (q < 0)) false q.num.natAbs q.den 0) = r
    rw [show f32.maxFin = 0x7f7fffff from rfl]
    rw [show (if q < 0 then 2^31 else 0 : Nat) = f32.sign (decide (q < 0)) by
      simp [Fmt.sign,show f32.signMaskNat = 2^31 from rfl]]
    split
    · rw [min_eq_left (by omega : r ≤ 0x7f800000)]
    · rw [min_eq_right (by omega : 0x7f800000 ≤ r)]
      cases decide (q < 0) <;> rfl
  rw [hround,Option.some.injEq] at ha hb ⊢
  by_cases hn : a < 0
  · have hn' : b < 0 := by
      by_contra h
      rw [ite_eq_left hn] at ha
      rw [ite_eq_right h] at hb
      have : m b ≤ 0x7f800000 := min_le_right ..
      omega
    have hn'' := hy.trans_lt hn'
    rw [ite_eq_left hn] at ha
    rw [ite_eq_left hn'] at hb
    rw [ite_eq_left hn'']
    have := hm b x (by rw [abs_of_neg hn',abs_of_neg hn'']; linarith)
    have := hm x a (by rw [abs_of_neg hn'',abs_of_neg hn]; linarith)
    omega
  · have h₀ := le_of_not_gt hn
    have h₁ := h₀.trans hx
    have h₂ := h₁.trans hy
    rw [ite_eq_right hn] at ha
    rw [ite_eq_right (not_lt.mpr h₂)] at hb
    rw [ite_eq_right (not_lt.mpr h₁)]
    have := hm a x (by rw [abs_of_nonneg h₀,abs_of_nonneg h₁]; exact hx)
    have := hm x b (by rw [abs_of_nonneg h₁,abs_of_nonneg h₂]; exact hy)
    omega

private theorem endpoint {q : ℚ} {c : Nat}
    (hc : f32.round .rn false false (ofRat q) = some c) (hq : |(q:ℝ)| ≤ 2^127) :
    (f32.ex false c).fin = true ∧
      |((f32.ex false c).toRat : ℝ) - q| ≤ |(q:ℝ)| / 2^24 + 1 / 2^150 ∧
      (0 ≤ (q:ℝ) → 0 ≤ ((f32.ex false c).toRat : ℝ)) := by
  have he : (ofRat q).toRat = q := by
    rw [ofRat,Ex.toRat,natAbs_div_den,zpow_zero,mul_one]
    by_cases h : q < 0
    · simp [h,abs_of_neg h]
    · simp [h,abs_of_nonneg (le_of_not_gt h)]
  have hh : |((ofRat q).toRat : ℝ)| ≤ 2^127 := by rw [he]; exact hq
  obtain ⟨w,hw,hf,hr,hs⟩ := f32_nearest (decide (q < 0)) (n:=q.num.natAbs) (q:=0) q.den_pos hh
  have h : w = c := Option.some.inj (hw.symm.trans hc)
  subst w
  unfold ofRat at he
  rw [he] at hr hs
  exact ⟨hf,hr.trans (max_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_left (by positivity))),hs⟩

theorem Rounds.nearest {z : ℝ} {c : Nat} (h : Rounds f32 z c) (hb : |z| ≤ 2^40) :
    (f32.ex false c).fin = true ∧
      |((f32.ex false c).toRat : ℝ) - z| ≤ |z| / 2^24 + 1 / 2^150 ∧
      (0 ≤ z → 0 ≤ ((f32.ex false c).toRat : ℝ)) := by
  obtain ⟨a,b,ha,hb',hca,hcb⟩ := h
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  let x := max a (-(2:ℚ)^40)
  let y := min b ((2:ℚ)^40)
  have hx : (x:ℝ) ≤ z := by
    unfold x
    rcases max_choice a (-(2:ℚ)^40) with h|h <;> rw [h]
    · exact ha
    · simpa using hl
  have hy : z ≤ (y:ℝ) := by
    unfold y
    rcases min_choice b ((2:ℚ)^40) with h|h <;> rw [h]
    · exact hb'
    · simpa using hu
  have hxy : x ≤ y := by exact_mod_cast hx.trans hy
  have hx' : -(2:ℝ)^40 ≤ x := by exact_mod_cast (show -(2:ℚ)^40 ≤ x from le_max_right ..)
  have hy' : (y:ℝ) ≤ 2^40 := by exact_mod_cast (show y ≤ (2:ℚ)^40 from min_le_right ..)
  have hax : a ≤ x := le_max_left ..
  have hyb : y ≤ b := min_le_left ..
  obtain ⟨hf,h₁,_⟩ := endpoint (f32_round_between hca hcb hax (hxy.trans hyb))
    ((abs_le.mpr ⟨hx',hx.trans hu⟩).trans (by norm_num))
  obtain ⟨_,h₂,hp⟩ := endpoint (f32_round_between hca hcb (hax.trans hxy) hyb)
    ((abs_le.mpr ⟨hl.trans hy,hy'⟩).trans (by norm_num))
  refine ⟨hf,abs_le.mpr ?_,fun hz => hp (hz.trans hy)⟩
  have h₃ := abs_sub_abs_le_abs_sub (x:ℝ) z
  have h₄ := abs_sub_abs_le_abs_sub (y:ℝ) z
  rw [abs_of_nonpos (sub_nonpos.mpr hx)] at h₃
  rw [abs_of_nonneg (sub_nonneg.mpr hy)] at h₄
  constructor
  · linarith only [(abs_le.mp h₂).1,h₄,hy]
  · linarith only [(abs_le.mp h₁).2,h₃,hx]

#print axioms Rounds.nearest

end Lachesis.Float
