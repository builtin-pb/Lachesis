import Kernels.SpeculativeTree.FPCuts

/-! # Rounding the sum at a representable bound -/

namespace Lachesis.SpeculativeTree
open Lachesis.Float

set_option maxRecDepth 4096

variable {a b c : Nat}

theorem add_round (ha : a < 0x7f800000) (hb : b < 0x7f800000) :
    f32.round .rn false false (ofRat ((f32.ex false a).toRat + (f32.ex false b).toRat)) =
      some (fp .add a b) := by
  let x := (f32.ex false a).toRat + (f32.ex false b).toRat
  have eq : (x:ℝ) = value a + value b := Rat.cast_add _ _
  have hx : 0 ≤ x := Rat.cast_nonneg (K := ℝ) |>.mp
    ((add_nonneg (unsigned_fin ha).2 (unsigned_fin hb).2).trans eq.ge)
  obtain ⟨s,n,e,hs,hv⟩ := sum_num (unsigned_fin ha).1 (unsigned_fin hb).1
  obtain ⟨_,_,he⟩ := unsigned_sum_ex ha hb
  rw [hs] at he
  cases he
  obtain ⟨p,hp⟩ := Fmt.round_fin (f := f32) (.inr rfl) (e := ofRat x) rfl
  suffices fp .add a b = p by rw [this]; exact hp
  apply fp_round
  change f32.round .rn false false ((f32.ex false a).add .rn (f32.ex false b)) = _
  rw [hs,← hp]
  simp only [ofRat,decide_eq_false hx.not_gt]
  apply round_congr _ (by decide) x.den_pos
  rw [mag_rat hx, eq,zpow_zero,mul_one]
  simpa only [num_value,Bool.false_eq_true,↓reduceIte,one_mul] using hv

theorem add_exact (ha : a < 0x7f800000) (hb : b < 0x7f800000) (hc : c < 0x7f800000)
    (h : value a + value b = value c) : fp .add a b = c := by
  have hv : (f32.ex false a).toRat + (f32.ex false b).toRat = (f32.ex false c).toRat := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_add]; exact h
  have hr := add_round ha hb
  rw [hv,round_ofRat_value hc] at hr
  exact (Option.some.inj hr).symm

theorem add_zero_value (ha : a < 0x7f800000) : value (fp .add a 0) = value a := by
  rw [add_exact ha (by decide : 0 < 0x7f800000) ha (by rw [show value 0 = 0 from f32_zero,add_zero])]

theorem zero_add_value (ha : a < 0x7f800000) : value (fp .add 0 a) = value a := by
  rw [add_exact (by decide : 0 < 0x7f800000) ha ha (by rw [show value 0 = 0 from f32_zero,zero_add])]

theorem le_fp_add (ha : a < 0x7f800000) (hb : b < 0x7f800000)
    (h : value a + value b ≤ 2^120) (hc : c < 0x7f800000)
    (hl : value c ≤ value a + value b) : value c ≤ value (fp .add a b) := by
  have hv : (f32.ex false c).toRat ≤ (f32.ex false a).toRat + (f32.ex false b).toRat := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_add]; exact hl
  have hs := unsigned_of_add ha hb h
  have h' := roundMono_f32 _ _ _ _ hv (round_ofRat_value hc) (add_round ha hb)
  rw [ord_unsigned hc.le,ord_unsigned hs.le] at h'
  exact (value_le_iff hc hs).mpr (by exact_mod_cast h')

theorem add_left_le (ha : a < 0x7f800000) (hb : b < 0x7f800000)
    (h : value a + value b ≤ 2^120) : value a ≤ value (fp .add a b) :=
  le_fp_add ha hb h ha (le_add_of_nonneg_right (unsigned_fin hb).2)

end Lachesis.SpeculativeTree
