import Kernels.SpeculativeTree.FPAdd

/-! # The half-ulp at and immediately below one -/

namespace Lachesis.SpeculativeTree
open Lachesis.Float

set_option maxRecDepth 4096

variable {a b : Nat}

private theorem one_gap : halfGap 0x3f800000 = 1/2^25 := by
  have h := halfGap_succ (p := 0x3f7fffff) (by decide)
  norm_num at h ⊢
  exact h

theorem fp_add_abs_one (ha : a < 0x7f800000) (hb : b < 0x7f800000)
    (h : value a + value b ≤ 1) :
    |value (fp .add a b) - (value a + value b)| ≤ 1/2^25 := by
  let y := value a + value b
  let q := fp .add a b
  have hy : 0 ≤ y := add_nonneg (unsigned_fin ha).2 (unsigned_fin hb).2
  have hq : q < 0x7f800000 := unsigned_of_add ha hb (h.trans (by norm_num))
  have hr : sInf {w | Rounds f32 y w} = q := by
    have he : y = (((f32.ex false a).toRat + (f32.ex false b).toRat:ℚ):ℝ) :=
      (Rat.cast_add _ _).symm
    rw [he]
    exact rounds_rat (Rat.cast_nonneg.mp (hy.trans he.le)) (add_round ha hb)
  have h₁ : q ≤ 0x3f800000 := by
    have hm := roundMono_f32 _ _ _ _
      (by apply (Rat.cast_le (K := ℝ)).mp; rw [Rat.cast_add, f32_one]; exact h)
      (add_round ha hb) (round_ofRat_value (by decide : 0x3f800000 < 0x7f800000))
    rw [ord_unsigned hq.le,ord_unsigned (by decide : 0x3f800000 ≤ 0x7f800000)] at hm
    exact_mod_cast hm
  have gap (i : Nat) (hi : i ≤ 0x3f800000) : halfGap i ≤ 1/2^25 :=
    (halfGap_mono (by omega) (by decide : 0x3f800000 < 0x7f800000)
      ((value_le_iff (by omega) (by decide)).mpr hi)).trans one_gap.le
  change |value q - y| ≤ _
  rw [abs_le]
  constructor
  · rcases h₁.eq_or_lt with e|e
    · rw [e,show value 0x3f800000 = 1 from f32_one]
      change y ≤ 1 at h
      linarith
    have hs : q+1 < 0x7f800000 := by omega
    have hu := (round_cut hy (h.trans (by norm_num)) hs).2
    rw [hr,below_iff (unsigned_fin hq).1 (unsigned_fin hs).1] at hu
    have hv : value q < value (q+1) := by rw [←not_le,value_le_iff hs hq]; omega
    have hg := gap (q+1) e
    unfold halfGap at hu hg
    rw [Nat.add_sub_cancel] at hu hg
    linarith [hu hv]
  · have hl := (round_cut hy (h.trans (by norm_num)) hq).1
    rw [hr,below_iff (unsigned_fin hq).1 (unsigned_fin hq).1] at hl
    linarith [not_lt.mp (mt hl (lt_irrefl _)), gap q h₁]

end Lachesis.SpeculativeTree
