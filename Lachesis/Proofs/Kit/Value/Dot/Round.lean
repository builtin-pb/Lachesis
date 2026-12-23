import Proofs.Kit.Value.Dot.Decode
import Proofs.Kit.Value.Dot.Fused

/-! # Rounding the Blackwell accumulator

D15 rounds the sum toward zero into `.f32`. The caller supplies the range. Below the smallest normal, a budget of at least that normal covers one subnormal step. An exact grid point needs no such budget.
-/

namespace Lachesis.Numerics

open Lachesis.Float (Fmt Ex f16 f32)

set_option maxRecDepth 2048

private theorem mag_rz (neg : Bool) {n : Nat} {q : ℤ} (hn : 0 < n)
    (hsize : (n : ℝ) * 2 ^ q < 2 ^ 127) :
    ∃ (L : ℤ) (r : Nat), -126 ≤ L ∧ L ≤ 127 ∧ r < 2^24 ∧ (-126 < L → 2^23 ≤ r) ∧
      f32.mag .rz neg false n 1 q = ((L+126)*2^23 + r).toNat ∧
      (r : ℝ) * 2 ^ (L-23) ≤ (n : ℝ) * 2 ^ q ∧
      (∀ R : ℝ, n * 2 ^ q ≤ R →
        (2 ^ (-126:ℤ) ≤ R ∨ ∃ v : Nat, (n : ℝ) * 2 ^ q = v * 2 ^ (-149:ℤ)) →
        (n : ℝ) * 2 ^ q - r * 2 ^ (L-23) ≤ R / 2^23) ∧
      (∀ (m : Nat) (u : ℤ), m < 2^24 → -149 ≤ u → (n : ℝ) * 2 ^ q = m * 2 ^ u → (r : ℝ) * 2 ^ (L-23) = n * 2 ^ q) := by
  let e := (n.log2 : ℤ) + q
  let L := max e (-126)
  let k := q - L + 23
  let r := ⌊(n : ℝ) * 2 ^ k⌋₊
  have h₀ : (2 : ℝ) ^ n.log2 ≤ n := by exact_mod_cast Nat.log2_self_le hn.ne'
  have h₁ : (n : ℝ) < 2 ^ (n.log2 + 1) := by exact_mod_cast Nat.lt_log2_self
  have he : e < 127 := by
    apply (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    rw [show e = (n.log2 : ℤ)+q from rfl,zpow_add₀ two_ne_zero,zpow_natCast]
    exact (mul_le_mul_of_nonneg_right h₀ (by positivity)).trans_lt (by simpa using hsize)
  refine ⟨L,r,le_max_right ..,max_le (by omega) (by decide),?_,?_,?_,?_,?_,?_⟩
  · apply (Nat.floor_lt (by positivity)).mpr
    refine (mul_lt_mul_of_pos_right h₁ (by positivity : (0 : ℝ) < 2 ^ k)).trans_le ?_
    rw [← zpow_natCast,← zpow_add₀ two_ne_zero,Nat.cast_pow,Nat.cast_ofNat,← zpow_natCast]
    apply zpow_le_zpow_right₀ (by norm_num)
    unfold k L e; omega
  · intro h
    apply Nat.le_floor
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₀ (by positivity : (0 : ℝ) ≤ 2 ^ k))
    rw [Nat.cast_pow,Nat.cast_ofNat,← zpow_natCast,← zpow_natCast (n := n.log2),← zpow_add₀ two_ne_zero]
    have : L = e := by unfold L at *; omega
    rw [show (n.log2 : ℤ) + k = (23 : ℤ) by unfold k e at *; omega]
    exact le_rfl
  · have hn' := Nat.log2_self_le hn.ne'
    have hf : f32.fracWidth = 23 := rfl
    have hb : f32.exponentBias = 127 := rfl
    simp only [Fmt.mag,Float.Mode.rint,hf,hb,show (1 : Nat).log2 = 0 from rfl,pow_zero,mul_one,one_mul,hn'.not_gt,
      ↓reduceIte,Nat.cast_zero,sub_zero,Nat.cast_ofNat,Bool.false_eq_true,Bool.false_and,Bool.and_false,
      Bool.toNat_false,add_zero,show (1:ℤ)-127 = -126 from rfl]
    unfold r
    rw [← floor_shift]
    split <;> rename_i hk
    · rw [show (-k).toNat = 0 by omega, pow_zero, Nat.div_one]
      unfold k L e
      omega
    · rw [show k.toNat = 0 by omega, pow_zero, mul_one]
      unfold k L e
      omega
  · exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : (0:ℝ) ≤ n*2^k))
      (by positivity : (0 : ℝ) ≤ 2 ^ (L-23))).trans_eq
      (by rw [mul_assoc,← zpow_add₀ two_ne_zero,show k+(L-23) = q by unfold k; omega])

  · intro R hR hlat
    have he₀ : (2 : ℝ) ^ e ≤ n * 2 ^ q := by
      unfold e
      rw [zpow_add₀ two_ne_zero,zpow_natCast]
      exact mul_le_mul_of_nonneg_right h₀ (by positivity)
    have hx : (n:ℝ) * 2 ^ k * 2 ^ (L-23) = n * 2 ^ q := by
      rw [mul_assoc,← zpow_add₀ two_ne_zero,show k+(L-23) = q by unfold k; omega]
    by_cases hs : R < 2 ^ (-126:ℤ)
    · have hl : L = -126 := by
        have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp ((he₀.trans hR).trans_lt hs)
        unfold L; omega
      obtain ⟨v,hv⟩ := hlat.resolve_left hs.not_ge
      have hv' : (n:ℝ) * 2 ^ k = v := by
        apply mul_right_cancel₀ (show (2 : ℝ) ^ (L-23) ≠ 0 by positivity)
        rw [hx,hv,hl]
        rfl
      have hr : r = v := by unfold r; rw [hv',Nat.floor_natCast]
      rw [hr,← hv',hx,sub_self]
      exact div_nonneg (le_trans (by positivity) hR) (by positivity)
    · have hl : (2 : ℝ) ^ L ≤ R := by
        unfold L; rcases max_choice e (-126) with h|h <;> rw [h]
        · exact he₀.trans hR
        · exact le_of_not_gt hs
      have ht := mul_le_mul_of_nonneg_right
        (Nat.lt_floor_add_one ((n:ℝ) * 2 ^ k)).le (by positivity : (0:ℝ) ≤ 2 ^ (L-23))
      rw [hx,add_mul,one_mul] at ht
      refine le_trans (sub_le_iff_le_add'.mpr ht) ?_
      rw [zpow_sub₀ two_ne_zero,show (2:ℝ) ^ (23:ℤ) = 2^23 by norm_num]
      exact div_le_div_of_nonneg_right hl (by positivity)
  · intro m u hm hu eq
    have he₀ : (2 : ℝ) ^ e ≤ n * 2 ^ q := by
      unfold e
      rw [zpow_add₀ two_ne_zero,zpow_natCast]
      exact mul_le_mul_of_nonneg_right h₀ (by positivity)
    have low : L-23 ≤ u := by
      have : (2:ℝ)^e < 2^(u+24) := by
        refine he₀.trans_lt ?_
        rw [eq,zpow_add₀ two_ne_zero,mul_comm]
        exact mul_lt_mul_of_pos_left (by exact_mod_cast hm) (by positivity)
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp this
      unfold L; omega
    have hx : (n:ℝ) * 2 ^ k * 2 ^ (L-23) = n * 2 ^ q := by
      rw [mul_assoc,← zpow_add₀ two_ne_zero,show k+(L-23) = q by unfold k; omega]
    have whole : (n:ℝ) * 2 ^ k = (m * 2 ^ (u-(L-23)).toNat : Nat) := by
      apply mul_right_cancel₀ (show (2 : ℝ) ^ (L-23) ≠ 0 by positivity)
      rw [hx,eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,← zpow_natCast,Int.toNat_of_nonneg (by omega),
        ← zpow_add₀ two_ne_zero,sub_add_cancel]
    have : (r:ℝ) = n * 2 ^ k := by unfold r; rw [whole,Nat.floor_natCast]
    rw [this,hx]

/-- Rounding toward zero loses at most one ulp at the given magnitude
budget. A subnormal below the budget floor may instead be exact. -/
theorem roundD_error {s q : ℤ} (h : (s.natAbs : ℝ) * 2 ^ q < 2 ^ 127) :
    ∃ w, roundD false f32 s q = some w ∧ (f32.ex false w).fin = true ∧
      |((f32.ex false w).toRat : ℝ)| ≤ (s.natAbs : ℝ) * 2 ^ q ∧
      (∀ R : ℝ, s.natAbs * 2 ^ q ≤ R →
        (2 ^ (-126:ℤ) ≤ R ∨ ∃ v : Nat, (s.natAbs : ℝ) * 2 ^ q = v * 2 ^ (-149:ℤ)) →
        |((f32.ex false w).toRat : ℝ) - s * 2 ^ q| ≤ R / 2^23) ∧
      (∀ (m : Nat) (u : ℤ), m < 2^24 → -149 ≤ u → (s.natAbs : ℝ) * 2 ^ q = m * 2 ^ u → ((f32.ex false w).toRat : ℝ) = s * 2 ^ q) := by
  by_cases hs : s = 0
  · subst s
    refine ⟨0,rfl,rfl,?_⟩
    rw [show f32.ex false 0 = Ex.num false 0 1 (-149) from rfl]
    simp [Ex.toRat]
    intros; positivity
  obtain ⟨L,r,hl,hu,hr,hn,hm,hv,ht,hx⟩ := mag_rz (decide (s < 0)) (Int.natAbs_pos.mpr hs) h
  let b := ((L+126)*2^23 + r).toNat
  have hb : b ≤ f32.maxFin := by
    change b ≤ 2139095039
    unfold b; omega
  let neg := if b = 0 then false else decide (s < 0)
  obtain ⟨hf,ha⟩ := Float.f32_signed_place neg hl hu hr hn
  refine ⟨f32.sign neg + b,?_,hf,?_⟩
  · unfold b at hb
    simp only [roundD,hs,↓reduceIte,show mode f32 = .rz from rfl,hm,ite_eq_left hb]
    change some (if b = 0 then 0 else f32.sign (decide (s < 0)) + b) = _
    unfold neg
    split
    next hz => rw [hz]; rfl
    rfl
  let a : ℝ := if s < 0 then -1 else 1
  have ha' : |a| = 1 := by unfold a; split <;> norm_num
  have he : (s : ℝ) = a * s.natAbs := by
    have hs' : s = (if s < 0 then (-1:ℤ) else 1) * s.natAbs := by split <;> omega
    simpa [a] using congrArg (fun n : ℤ => (n:ℝ)) hs'
  have hw : ((f32.ex false (f32.sign neg + b)).toRat : ℝ) = a * (r * 2 ^ (L-23)) := by
    rw [ha]
    by_cases hb' : b = 0
    · have : r = 0 := by unfold b at hb'; omega
      simp [this]
    · simp [a,neg,hb']
  rw [hw,abs_mul,ha',one_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ r * 2 ^ (L-23))]
  refine ⟨hv,fun R hR hlat => ?_,fun m u small low eq => by rw [he,hx m u small low eq]; ring⟩
  rw [he,mul_assoc a (s.natAbs : ℝ),← mul_sub,abs_mul,ha',one_mul,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hv)]
  exact ht R hR hlat

theorem roundD_abs {s q : ℤ} (h : (s.natAbs : ℝ) * 2 ^ q < 2 ^ 127) :
    ∃ w, roundD false f32 s q = some w ∧ (f32.ex false w).fin = true ∧
      |((f32.ex false w).toRat : ℝ)| ≤ (s.natAbs : ℝ) * 2 ^ q := by
  obtain ⟨w,hw,hf,hm,_⟩ := roundD_error h
  exact ⟨w,hw,hf,hm⟩

#print axioms roundD_error

end Lachesis.Numerics
