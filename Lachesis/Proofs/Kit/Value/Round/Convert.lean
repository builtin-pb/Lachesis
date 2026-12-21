import Proofs.Kit.Value.Round.Flush
import Proofs.Kit.Value.Packed

/-!
# Bounds at a change of format

A finite word is zero or separated from zero by the least subnormal.
This also makes exactness at zero follow from the rounding estimate.
For a packed conversion, the chosen input alone needs to be finite
and in range. The other element can even be an unspecified NaN.
-/

namespace Lachesis.Float

variable {w hi lo i y : Nat}

/-- Nonzero finite values are at least one least-subnormal step from zero. -/
theorem Fmt.gap {f : Fmt} (hf : (f.ex false w).fin = true) :
    ((f.ex false w).toRat : ℝ) = 0 ∨
    (2:ℝ) ^ (1 - (f.exponentBias : ℤ) - f.fracWidth) ≤ |((f.ex false w).toRat : ℝ)| := by
  obtain ⟨t,ht⟩ := Fmt.decode_fin hf
  obtain ⟨hp,he,_⟩ := Fmt.decode_place ht
  rw [← abs_eq_zero,(Fmt.abs_decode ht).2]
  rcases Nat.eq_zero_or_pos t.sig.natAbs with h|h
  · left; simp [h]
  right
  have hm : (2:ℝ)^(1 - (f.exponentBias : ℤ) - f.fracWidth) ≤ 2^(t.exp-t.frac) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hn : (1:ℝ) ≤ t.sig.natAbs := by exact_mod_cast Nat.succ_le_of_lt h
  exact hm.trans (le_mul_of_one_le_left (by positivity) hn)

theorem f16_gap (hf : (f16.ex false w).fin = true) :
    ((f16.ex false w).toRat : ℝ) = 0 ∨ 1/2^24 ≤ |((f16.ex false w).toRat : ℝ)| := by
  apply (Fmt.gap hf).imp_right
  exact le_trans (by change (1:ℝ)/2^24 ≤ 2^(-24:ℤ); norm_num)

theorem f32_bound (hf : (f32.ex false w).fin = true) :
    |((f32.ex false w).toRat : ℝ)| ≤ 2^128 := by
  have hb := f32_magnitude hf
  obtain ⟨s,_,_,he⟩ := f32_raw rfl hb
  rw [he,num_abs,Nat.cast_one,div_one]
  have hn : (((if w%2^31/2^23 = 0 then 0 else 2^23) + w%2^31%2^23 : Nat) : ℝ) ≤ 2^24 := by
    norm_cast; split <;> omega
  have hm : (2:ℝ)^((max (w%2^31/2^23) 1 : Nat) - (150:ℤ)) ≤ 2^(104:ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  exact (mul_le_mul hn hm (by positivity) (by positivity)).trans (by norm_num)

theorem half_bits {e : Ex} (h : f16.round .rn false false e = some w) :
    w < 2^16 := by
  have hi : ∀ s, f16.inf s = some (f16.sign s + 0x7c00) := by intro s; cases s <;> rfl
  have hs : ∀ s, f16.sign s ≤ 2^15 := by intro s; cases s <;> decide
  have hl : f16.low = 0 := rfl
  cases e with
  | nan c => cases c <;> simp [Fmt.round,hl] at h; rw [← h]; decide
  | inf s => simp [Fmt.round,hi,hl] at h; have := hs s; omega
  | num s n d q =>
    have := hs s
    simp only [Fmt.round,hi,show f16.maxFin = 31743 from rfl,hl,pow_zero,mul_one,Option.map_id'] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> omega

/-- A specified lane determines its exact bits even if the other lane is a NaN. -/
theorem half_words
    (hg : (AluOp.fcvt (.flt f32) f16 2 1 .rn false false false).gives [hi,lo] y) :
    y < 2^32 ∧ ∀ ⦃i w⦄, i < 2 →
      f16.round .rn false false (f32.ex false (if i = 0 then lo else hi)) = some w →
      y / 2^(16*i) % 2^16 = w := by
  let out := fun x => f16.round .rn false false (f32.ex false x)
  let es := [out lo,out hi]
  have he : (AluOp.fcvt (.flt f32) f16 2 1 .rn false false false).lanes [hi,lo] =
      some (f16,es) := by
    simp [AluOp.lanes,CvtSrc.bits,CvtSrc.ex,cvtFtz,es,out,-Nat.reducePow]
  have hw {i w} (hi' : i < 2)
      (hr : f16.round .rn false false (f32.ex false (if i = 0 then lo else hi)) = some w) :
      es[i]? = some (some w) := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> exact congrArg some hr
  simp only [AluOp.gives,AluOp.unspec,AluOp.apply,he,show f16.bits = 16 from rfl] at hg
  by_cases hall : es.all (·.isSome) = true
  · rw [ite_eq_left hall] at hg
    obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall (out lo) (by simp [es]))
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall (out hi) (by simp [es]))
    have h₁ := half_bits hu
    have h₂ := half_bits hv
    have he' : y = cat 16 v u := by
      simpa [es,hu,hv,cat,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂,-Nat.reducePow] using beq_iff_eq.mp hg
    refine ⟨by rw [he',cat]; omega,?_⟩
    intro i w hi' hr
    have hw := hw hi' hr
    change bits y (16*i) 16 = w
    rw [he',bits_cat hi' h₁ h₂]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simpa [es,hu,hv] using hw
  · rw [ite_eq_right hall] at hg
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hg
    refine ⟨hg.1,?_⟩
    intro i w hi' hr
    have hv := hg.2 (some w,i) (List.mem_zipIdx_iff_getElem?.mpr (hw hi' hr))
    simpa [bits,Nat.mul_comm i 16] using hv

theorem f16_convert_lt
    (hg : (AluOp.fcvt (.flt f32) f16 2 1 .rn false false false).gives [hi,lo] y) :
    y < 2^32 := (half_words hg).1

theorem f16_convert
    (hg : (AluOp.fcvt (.flt f32) f16 2 1 .rn false false false).gives [hi,lo] y)
    (hi' : i < 2)
    (hf : (f32.ex false (if i = 0 then lo else hi)).fin = true)
    (hb : |((f32.ex false (if i = 0 then lo else hi)).toRat : ℝ)| ≤ 65504) :
    let x := if i = 0 then lo else hi
    let w := y / 2^(16*i) % 2^16
    let a := ((f32.ex false x).toRat : ℝ)
    let b := ((f16.ex false w).toRat : ℝ)
    (f16.ex false w).fin = true ∧ |b-a| ≤ max (|a|/2^11) (1/2^25) ∧
      (0 ≤ a → 0 ≤ b) ∧ (a = 0 → b = 0) := by
  let x := if i = 0 then lo else hi
  obtain ⟨t,ht⟩ := Fmt.decode_fin hf
  have he : f32.ex false x = .num (f32.model x).signBit t.sig.natAbs 1 (t.exp-t.frac) := by
    change f32.decode x = _ at ht
    rw [Fmt.ex,ht]; rfl
  change |((f32.ex false x).toRat : ℝ)| ≤ 65504 at hb
  rw [he] at hb
  obtain ⟨w,hr,hfin,herr,hn⟩ := f16_nearest _ (by decide : 0 < 1) hb
  rw [← he] at hr herr hn
  dsimp only
  rw [(half_words hg).2 hi' hr]
  refine ⟨hfin,herr,hn,?_⟩
  intro hz
  rcases f16_gap hfin with h|h
  · exact h
  change ((f32.ex false x).toRat : ℝ) = 0 at hz
  rw [hz] at herr
  norm_num at herr h
  linarith

#print axioms f16_gap
#print axioms f32_bound
#print axioms half_bits
#print axioms f16_convert_lt
#print axioms f16_convert

end Lachesis.Float
