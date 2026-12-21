import Proofs.Kit.Value.Exact
import Proofs.Kit.Value.Round.Word

/-!
# Single-precision words at a binade boundary

The encoding in `f32_signed_place` also describes every finite word.
This gives both the separation from zero and the gap just below 1,
without enumerating exponents or significands.
-/

namespace Lachesis.Float

set_option maxRecDepth 2048

variable {w : Nat}

/-- Rounding a finite word to itself makes the finite encoding bound
available even before we identify the exponent. -/
theorem f32_finite_word (hw : w < 2^32) (hf : (f32.ex false w).fin = true) :
    ∃ (s : Bool) (L : ℤ) (r : Nat), -126 ≤ L ∧ r < 2^24 ∧ (-126 < L → 2^23 ≤ r) ∧
      w = f32.sign s + ((L+126)*2^23 + r).toNat ∧
      ((f32.ex false w).toRat : ℝ) = (if s then -1 else 1) * (r : ℝ) * 2 ^ (L - 23) := by
  obtain ⟨t,ht⟩ := Fmt.decode_fin hf
  have h := f32_round_ex .rn hw hf
  rw [Fmt.ex,ht,Fmt.round] at h
  generalize (f32.model w).signBit = s at h
  simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte,show f32.low = 0 from rfl,pow_zero,mul_one,
    Option.map_id'] at h
  generalize (if t.sig.natAbs = 0 then 0 else f32.mag .rn s false t.sig.natAbs 1 (t.exp - t.frac)) = b at h
  split at h
  next hb =>
    have hw' := (Option.some.inj h).symm
    change b ≤ 2139095039 at hb
    let L : ℤ := (max (b/2^23) 1 : Nat) - (127:ℤ)
    let r := b % 2^23 + if b < 2^23 then 0 else 2^23
    have hl : -126 ≤ L := by unfold L; omega
    have hu : L ≤ 127 := by unfold L; omega
    have hr : r < 2^24 := by unfold r; split <;> omega
    have hn : -126 < L → 2^23 ≤ r := by unfold r L; split <;> omega
    have he : w = f32.sign s + ((L+126)*2^23 + r).toNat := by unfold L r; split <;> omega
    refine ⟨s,L,r,hl,hr,hn,he,?_⟩
    rw [he]
    exact (f32_signed_place s hl hu hr hn).2
  next =>
    cases s <;> first
      | change some 0xff800000 = some w at h; cases h; contradiction
      | change some 0x7f800000 = some w at h; cases h; contradiction

theorem f32_zero_of_tiny (hw : w < 2^32) (hf : (f32.ex false w).fin = true)
    (ht : |((f32.ex false w).toRat : ℝ)| < 1 / 2^149) : w = 0 ∨ w = 0x80000000 := by
  obtain ⟨s,L,r,hl,_,hn,he,h⟩ := f32_finite_word hw hf
  rw [h,abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ r from Nat.cast_nonneg _),
    abs_of_pos (show (0:ℝ) < 2^(L-23) by positivity),
    show |(if s then -1 else 1 : ℝ)| = 1 by cases s <;> norm_num, one_mul] at ht
  have hr : r = 0 := by
    by_contra hz
    have hp : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    have hm : (2:ℝ)^(-149:ℤ) ≤ 2^(L-23) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have := mul_le_mul hp hm (by positivity) (by positivity)
    norm_num at this
    linarith
  have hL : L = -126 := by omega
  rw [he,hL,hr]
  cases s <;> decide

/-- Every finite word strictly above 1's predecessor and below 2
has raw exponent 127. -/
theorem f32_unit (hw : w < 2^32) (hf : (f32.ex false w).fin = true)
    (hlo : 1 - 1 / 2^24 < ((f32.ex false w).toRat : ℝ))
    (hhi : ((f32.ex false w).toRat : ℝ) < 2) :
    ∃ r : Nat, 2^23 ≤ r ∧ r < 2^24 ∧ w = 126*2^23 + r ∧
      ((f32.ex false w).toRat : ℝ) = (r : ℝ) / 2^23 := by
  obtain ⟨s,L,r,hl,hr,hn,he,h⟩ := f32_finite_word hw hf
  have hs : s = false := by
    cases s
    · rfl
    have hp : 0 ≤ (r:ℝ)*2^(L-23) := by positivity
    simp only [↓reduceIte] at h
    linarith
  rw [hs] at he h
  simp only [Bool.false_eq_true,↓reduceIte,one_mul] at h
  have hL : L = 0 := by
    rcases lt_trichotomy L 0 with hn'|h0|hp
    · have hb : (r:ℝ) ≤ 2^24 - 1 := by rw [le_sub_iff_add_le]; exact_mod_cast (show r+1 ≤ 2^24 by omega)
      have hm : (2:ℝ)^(L-23) ≤ 2^(-24:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have := mul_le_mul hb hm (by positivity) (by norm_num)
      norm_num at this
      linarith
    · exact h0
    · have hb : (2:ℝ)^23 ≤ r := by exact_mod_cast hn (by omega)
      have hm : (2:ℝ)^(-22:ℤ) ≤ 2^(L-23) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have := mul_le_mul hb hm (by positivity) (by positivity)
      norm_num at this
      linarith
  refine ⟨r,hn (by omega),hr,?_,?_⟩
  · rw [show f32.sign false = 0 from rfl] at he
    omega
  · rw [h,hL]
    norm_num
    ring

#print axioms f32_finite_word
#print axioms f32_unit

end Lachesis.Float
