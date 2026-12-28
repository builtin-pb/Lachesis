import Kernels.SpeculativeTree.FPRounds

/-! # Positive and zero encodings

Unsigned encodings below positive infinity are in the order of their
values. These include +0 and every positive subnormal. -/

namespace Lachesis.SpeculativeTree
open Lachesis.Float

set_option maxRecDepth 4096

variable {a b q : Nat}

theorem unsigned_of_nonneg (hq : (f32.ex false q).fin ∧ 0 ≤ value q) :
    ∃ p, p < 0x7f800000 ∧ value p = value q := by
  obtain ⟨s,n,e,h⟩ := ex_num hq.1
  cases s
  · have hr := round_back hq.1
    rw [h] at hr
    refine ⟨q%2^32, lt_of_le_of_ne (unsigned_round hr) ?_, by rw [value,f32_ex_mod]; rfl⟩
    intro he
    have hf := hq.1
    rw [← f32_ex_mod q false, he] at hf
    contradiction
  · refine ⟨0,by decide,le_antisymm (f32_zero.trans_le hq.2) ?_⟩
    rw [value,value,h,num_value,f32_zero]
    simp
    positivity

theorem unsigned_sum_ex (ha : a < 0x7f800000) (hb : b < 0x7f800000) :
    ∃ k e, (f32.ex false a).add .rn (f32.ex false b) = .num false k 1 e := by
  obtain ⟨n,e,h⟩ := unsigned_ex ha
  obtain ⟨m,p,h'⟩ := unsigned_ex hb
  rw [h,h']
  simp [Ex.add, Ex.over]
  intro; positivity

theorem unsigned_of_add (ha : a < 0x7f800000) (hb : b < 0x7f800000)
    (h : value a + value b ≤ 2^120) : fp .add a b < 0x7f800000 := by
  have hs := (fp_add_rel (unsigned_fin ha) (unsigned_fin hb) h).1
  obtain ⟨k,e,he⟩ := unsigned_sum_ex ha hb
  obtain ⟨w,hw⟩ := Fmt.round_fin (f := f32) (.inr rfl) (e := .num false k 1 e) rfl
  have hw' : fp .add a b = w := by
    apply fp_round
    change f32.round .rn false false ((f32.ex false a).add .rn (f32.ex false b)) = _
    rw [he,hw]
  rw [hw'] at hs ⊢
  exact lt_of_le_of_ne (unsigned_round hw) (by intro h; rw [h] at hs; contradiction)

theorem round_ofRat_value (ha : a < 0x7f800000) :
    f32.round .rn false false (ofRat (f32.ex false a).toRat) = some a := by
  have hx : 0 ≤ (f32.ex false a).toRat := by exact_mod_cast (show
    (0:ℝ) ≤ (f32.ex false a).toRat from (unsigned_fin ha).2)
  have hr := f32_round_ex .rn (show a < 2^32 by omega) (unsigned_fin ha).1
  obtain ⟨n,e,he⟩ := unsigned_ex ha
  simp only [ofRat,decide_eq_false hx.not_gt]
  rw [← hr]
  let x := (f32.ex false a).toRat
  conv_rhs => rw [he]
  apply round_congr _ x.den_pos (by decide)
  rw [mag_rat hx]
  rw [he,num_value]
  simp

theorem value_le_iff (ha : a < 0x7f800000) (hb : b < 0x7f800000) :
    value a ≤ value b ↔ a ≤ b := by
  have key : ∀ {x y : Nat}, x < 0x7f800000 → y < 0x7f800000 → value x ≤ value y → x ≤ y := by
    intro x y hx hy h
    have h' := roundMono_f32 _ _ _ _ (Rat.cast_le.mp h)
      (round_ofRat_value hx) (round_ofRat_value hy)
    rw [ord_unsigned hx.le,ord_unsigned hy.le] at h'
    exact_mod_cast h'
  refine ⟨key ha hb, fun h => not_lt.mp fun lt => ?_⟩
  obtain rfl := h.antisymm (key hb ha lt.le)
  exact lt_irrefl _ lt

end Lachesis.SpeculativeTree
