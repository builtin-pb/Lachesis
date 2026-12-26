import Proofs.Kit.Value.Round.Arithmetic
import Proofs.Kit.Value.Splice.Fields

/-!
# Flush-to-zero at a finite single-precision word

The word inside Err.Holds has no width premise. Work modulo the format
width, as Fmt.model and Fmt.ord do. For a finite result the output flush
agrees with the input flush on an already rounded word.
-/

namespace Lachesis.Float

open FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 2048

variable {w b : Nat} {s : Bool}

theorem f32_magnitude (hf : (f32.ex false w).fin = true) : w % 2^31 < 255*2^23 := by
  obtain ⟨t,ht⟩ := Fmt.decode_fin hf
  let v := f32.model w
  have h : v.expField ≠ 255 := by
    rw [Fmt.decode] at ht
    dsimp only at ht
    split at ht
    · contradiction
    next hv =>
      change ¬ ((v.expField == 255 && v.fracField != 0) || (v.expField == 255 && v.fracField == 0)) = true at hv
      intro he
      by_cases hr : v.fracField = 0 <;> simp [he,hr] at hv
  have hw : v.toNatBits = w % 2^32 := by
    change w / 2^0 % 2^32 = _
    simp
  rw [Model.expField_eq_internal_apply,Model.Internal.expField,hw] at h
  change (((w % 2^32) >>> (23 : Nat)) &&& (2^8-1)) ≠ 255 at h
  rw [Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod] at h
  omega

theorem f32_raw (hb : w % 2^31 = b) (ht : b < 255*2^23) :
    ∃ s : Bool, w % 2^32 = f32.sign s + b ∧
      f32.ord w = (if s then -(b : ℤ) else (b:ℤ)) ∧
      f32.ex false w = .num s ((if b/2^23 = 0 then 0 else 2^23) + b%2^23) 1
        ((max (b/2^23) 1 : Nat) - (150:ℤ)) := by
  let s := decide (w / 2^31 % 2 = 1)
  have hw : w % 2^32 = f32.sign s + b := by
    change _ = (if s then 2^31 else 0) + b
    simp only [s,decide_eq_true_eq]
    split <;> omega
  refine ⟨s,hw,?_,?_⟩
  · simp only [Fmt.ord,show f32.signMaskNat = 2^31 from rfl,hb,s,decide_eq_true_eq]
  have h := Fmt.ex_fields (f := f32) (x := w) (s := s) (e := b/2^23) (r := b%2^23) (.inr (.inr rfl))
    (by change b/2^23 < 255; omega) (by change b%2^23 < 2^23; omega)
    (by change w%2^32 = _ + (b/2^23*2^23+b%2^23); omega)
  rw [h]
  simp only [show f32.exponentBias = 127 from rfl,show f32.fracWidth = 23 from rfl]
  congr 1
  omega

private theorem ftz_input {n : Nat} {q : ℤ}
    (he : f32.ex false w = .num s n 1 q) :
    f32.ex true w = .num s (if n < 2^23 then 0 else n) 1 q := by
  cases ht : f32.decode w with
  | none => simp only [Fmt.ex,ht] at he; split at he <;> contradiction
  | some t =>
    have h : t.frac = 23 := (Fmt.decode_place ht).1
    simp only [Fmt.ex,ht,Bool.false_and,Bool.false_eq_true,↓reduceIte,Ex.num.injEq] at he
    obtain ⟨rfl,rfl,-,rfl⟩ := he
    simp [Fmt.ex,ht,h]

private theorem mag_ftz (s : Bool) {n : Nat} (q : ℤ) (hn : 0 < n) (hh : n < 2^24) :
    let l := (n.log2 : ℤ) + q
    let sig := n * 2 ^ (23-n.log2)
    f32.mag .rn s true n 1 q =
      if l < -126 then 0 else ((l+126)*2^23 + sig).toNat := by
  intro l sig
  have h₀ := Nat.log2_self_le hn.ne'
  have h₁ : n.log2 ≤ 23 := by
    by_contra! h
    exact hh.not_ge ((Nat.le_log2 hn.ne').mp h)
  have h₂ : 2^23 ≤ sig ∧ sig < 2^24 := by
    constructor
    · refine le_trans ?_ (Nat.mul_le_mul_right (2^(23-n.log2)) h₀)
      rw [← pow_add, Nat.add_sub_of_le h₁]
    · have hn' : n < 2^(n.log2+1) := Nat.lt_log2_self
      refine lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hn' (Nat.two_pow_pos (23-n.log2))) ?_
      rw [← pow_add,show n.log2+1+(23-n.log2) = 24 by omega]
  have hk : q - ((n.log2:ℤ)+q) + 23 = (23:ℤ) - n.log2 := by omega
  simp only [Fmt.mag,Mode.rint,show f32.fracWidth = 23 from rfl,show f32.exponentBias = 127 from rfl,
    show (1:Nat).log2 = 0 from rfl,pow_zero,mul_one,one_mul,h₀.not_gt,↓reduceIte,
    Nat.cast_zero,sub_zero,Nat.cast_ofNat, hk,show (-((23:ℤ)-n.log2)).toNat = 0 by omega,
    show ((23:ℤ)-n.log2).toNat = 23-n.log2 by omega,Bool.true_and,
    Nat.div_one,Nat.mod_one,bne_self_eq_false,Bool.false_and,Bool.toNat_false,add_zero,
    decide_eq_true_eq]
  change (if ((l+127-1)*2^23 + (↑sig:ℤ)) < 2^23 then 0 else ((l+127-1)*2^23+sig).toNat) = _
  split_ifs <;> omega


/-- At finite words the flush of a result and the flush of an input
agree. An affected value lies strictly below the least normal. -/
theorem f32_flush (hf : (f32.ex false w).fin = true) :
    f32.ex false (f32.flush true w) = f32.ex true w ∧
      (if w % 2^31 < 2^23 then
        (∃ neg, f32.ex true w = .num neg 0 1 (-149)) ∧ |((f32.ex false w).toRat : ℝ)| < 1/2^126
      else f32.ex true w = f32.ex false w) := by
  let b := w % 2^31
  have hb : b < 255*2^23 := f32_magnitude hf
  obtain ⟨s,hw,-,he⟩ := f32_raw (b := b) rfl hb
  have h := ftz_input he
  split
  next hl =>
    change b < 2^23 at hl
    have hl' : b / 2^23 = 0 := Nat.div_eq_of_lt hl
    simp only [hl',max_eq_right (Nat.zero_le 1),↓reduceIte,zero_add,
      Nat.mod_eq_of_lt hl,hl] at h he
    change f32.ex false w = .num s b 1 (-149) at he
    change f32.ex true w = .num s 0 1 (-149) at h
    refine ⟨?_,⟨s,h⟩,?_⟩
    · have hm : (if b = 0 then 0 else f32.mag .rn s true b 1 (-149)) = 0 := by
        split
        · rfl
        next hne =>
          have : b.log2 < 23 := by
            by_contra! e
            exact hl.not_ge ((Nat.le_log2 hne).mp e)
          rw [mag_ftz s _ (Nat.pos_of_ne_zero hne) (by omega),ite_eq_left (by omega)]
      rw [Fmt.flush,ite_eq_left rfl,he]
      simp only [Fmt.round,show f32.low = 0 from rfl,pow_zero,mul_one,Option.map_id']
      rw [hm,ite_eq_left (Nat.zero_le _),Option.getD_some,h]
      cases s <;> rfl
    · rw [he,num_abs]
      have hr : (b:ℝ) < 2^23 := by exact_mod_cast hl
      norm_num
      linarith
  next hl =>
    change ¬b < 2^23 at hl
    have hx : b / 2^23 ≠ 0 := by omega
    let n := 2^23+b%2^23
    have hn : 2^23 ≤ n := by unfold n; omega
    have hh : n < 2^24 := by unfold n; omega
    have hz : n ≠ 0 := by omega
    have hl₂ : n.log2 = 23 := by
      have h₁ := (Nat.le_log2 hz).mpr hn
      have h₂ : ¬24 ≤ n.log2 := fun h => hh.not_ge ((Nat.le_log2 hz).mp h)
      omega
    let q := (max (b/2^23) 1 : Nat) - (150:ℤ)
    have he' : f32.ex false w = .num s n 1 q := by simpa only [ite_eq_right hx] using he
    have h' : f32.ex true w = f32.ex false w := by
      rw [ftz_input he',ite_eq_right hn.not_gt,he']
    refine ⟨?_,h'⟩
    have hm : f32.mag .rn s true n 1 q = b := by
      rw [mag_ftz s q (Nat.pos_of_ne_zero hz) hh,hl₂,show (23:Nat)-23 = 0 from rfl,pow_zero,mul_one]
      dsimp only [q,n]
      split <;> omega
    have hw' : f32.flush true w = w % 2^32 := by
      rw [Fmt.flush,ite_eq_left rfl,he']
      simp only [Fmt.round,show f32.low = 0 from rfl,pow_zero,mul_one,Option.map_id']
      rw [ite_eq_right hz,hm,ite_eq_left (by change b ≤ 2139095039; omega), Option.getD_some,hw]
    rw [h',hw',f32_ex_mod]

theorem f32_flush_error (hf : (f32.ex false w).fin = true) :
    (f32.ex false (f32.flush true w)).fin = true ∧
      |((f32.ex false (f32.flush true w)).toRat : ℝ) - ((f32.ex false w).toRat : ℝ)| ≤ 1/2^126 := by
  obtain ⟨he,h⟩ := f32_flush hf
  rw [he]
  split at h
  · obtain ⟨⟨s,hs⟩,hl⟩ := h
    rw [hs]
    refine ⟨rfl,?_⟩
    simpa [Ex.toRat] using hl.le
  rw [h]
  exact ⟨hf,by rw [sub_self,abs_zero]; positivity⟩

theorem f32_normal (hf : (f32.ex false w).fin = true)
    (hl : 1/2^126 ≤ |((f32.ex false w).toRat : ℝ)|) : f32.ex true w = f32.ex false w := by
  have h := (f32_flush hf).2
  split at h
  · exact absurd h.2 hl.not_gt
  exact h

#print axioms f32_flush_error

end Lachesis.Float
