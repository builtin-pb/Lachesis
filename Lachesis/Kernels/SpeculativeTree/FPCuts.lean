import Kernels.SpeculativeTree.FPBetween

/-! # Boundaries of the rounded product

The comparison is strict except for a possible tie at the midpoint.
The proof deals with rational and irrational uniforms and with a total
as small as the least subnormal. -/

namespace Lachesis.SpeculativeTree
open Lachesis.Float

set_option maxRecDepth 4096

variable {p q w : Nat} {y : ℝ}

private theorem large_value : value (167*2^23) = 2^40 := by
  have h := Fmt.ex_fields (f := f32) (x := 167*2^23) (s := false) (e := 167) (r := 0)
    (.inr (.inr rfl)) (by decide) (by decide) (by decide)
  rw [value,h,num_value]
  norm_num [show f32.exponentBias = 127 from rfl,show f32.fracWidth = 23 from rfl]

private theorem rounds_mem (hy : 0 ≤ y) (hu : y ≤ 2^40) :
    Rounds f32 y (sInf {w | Rounds f32 y w}) := by
  classical
  apply Nat.sInf_mem (s := {w | Rounds f32 y w})
  by_cases h : ∃ a : ℚ, (a:ℝ) = y
  · obtain ⟨a,rfl⟩ := h
    obtain ⟨c,hc⟩ := Fmt.round_fin (f := f32) (.inr rfl) (e := ofRat a) rfl
    exact ⟨c, a, a, le_rfl, le_rfl, hc, hc⟩
  have irr (q : Nat) : value q ≠ y := fun he => h ⟨_,he⟩
  have ex : ∃ q : Nat, q < 0x7f800000 ∧ y ≤ value q :=
    ⟨167*2^23, by decide, hu.trans large_value.ge⟩
  have neigh : ∃ p : Nat, p+1 < 0x7f800000 ∧ value p < y ∧ y < value (p+1) := by
    have hh := Nat.find_spec ex
    generalize he : Nat.find ex = q at hh
    have ht := hh.2.lt_of_ne (irr q).symm
    cases q with
    | zero => rw [show value 0 = 0 from f32_zero] at ht; exact (hy.not_gt ht).elim
    | succ p =>
      refine ⟨p,hh.1,lt_of_not_ge (fun hp => ?_),ht⟩
      exact Nat.find_min ex (show p < Nat.find ex by omega) ⟨by omega,hp⟩
  obtain ⟨p,hp,hl,hr⟩ := neigh
  have ne : value (p+1) - halfGap (p+1) ≠ y := by
    intro e
    refine h ⟨(f32.ex false (p+1)).toRat -
      ((f32.ex false (p+1)).toRat - (f32.ex false p).toRat)/2,?_⟩
    simpa [value,halfGap] using e
  rcases lt_or_gt_of_ne ne with hn|hn
  · obtain ⟨a,ha,hb⟩ := exists_rat_btwn (max_lt hn hl)
    obtain ⟨ha,ha'⟩ := max_lt_iff.mp ha
    exact ⟨p+1, a, (f32.ex false (p+1)).toRat, hb.le, hr.le,
      (round_between hp ha' (hb.trans hr)).2 ha,round_ofRat_value hp⟩
  · obtain ⟨a,ha,hb⟩ := exists_rat_btwn (lt_min hn hr)
    obtain ⟨hb,hb'⟩ := lt_min_iff.mp hb
    exact ⟨p, (f32.ex false p).toRat, a, hl.le, ha.le,round_ofRat_value (by omega),
      (round_between hp (hl.trans ha) hb').1 hb⟩

private theorem rounded_le (hy : 0 ≤ y) (h : Rounds f32 y w)
    {x : ℚ} (hl : y ≤ x) (hw : f32.round .rn false false (ofRat x) = some p) :
    w ≤ p := by
  obtain ⟨a,b,ha,hb,h₁,h₂⟩ := h
  have hr := roundMono_f32 _ _ _ _ (Rat.cast_le.mp (ha.trans hl)) h₁ hw
  rw [ord_unsigned (rat_unsigned (Rat.cast_nonneg.mp (hy.trans hb)) h₂),
    ord_unsigned (rat_unsigned (Rat.cast_nonneg.mp (hy.trans hl)) hw)] at hr
  exact_mod_cast hr

theorem rounded_unsigned (hy : 0 ≤ y) (hu : y ≤ 2^40) :
    sInf {w | Rounds f32 y w} < 0x7f800000 := by
  have hq : 167*2^23 < 0x7f800000 := by decide
  exact (rounded_le hy (rounds_mem hy hu) (hu.trans large_value.ge)
    (round_ofRat_value hq)).trans_lt hq

theorem round_cut (hy : 0 ≤ y) (hu : y ≤ 2^40) (hq : q < 0x7f800000) :
    let w := sInf {w | Rounds f32 y w}
    (y < value q - halfGap q → below w q) ∧ (below w q → y ≤ value q - halfGap q) := by
  intro w
  have hw : w < 0x7f800000 := rounded_unsigned hy hu
  have hc : Rounds f32 y w := rounds_mem hy hu
  have lt : below w q = true ↔ w < q := by
    rw [below_iff (unsigned_fin hw).1 (unsigned_fin hq).1,
      ← not_le, value_le_iff hq hw, not_le]
  rw [lt]
  cases q with
  | zero =>
    rw [halfGap_zero,show value 0 = 0 from f32_zero,sub_zero]
    exact ⟨fun h => (hy.not_gt h).elim,fun h => (Nat.not_lt_zero _ h).elim⟩
  | succ p =>
    have hp : p < 0x7f800000 := by omega
    have hlt : value p < value (p+1) := by
      rw [← not_le, value_le_iff hq hp]; omega
    have hmid : value p < value (p+1) - halfGap (p+1) ∧
        value (p+1) - halfGap (p+1) < value (p+1) := by
      rw [halfGap,Nat.add_sub_cancel]
      constructor <;> linarith
    constructor
    · intro h
      obtain ⟨x,hx,hx'⟩ := exists_rat_btwn (max_lt h hmid.1)
      obtain ⟨ha,hb⟩ := max_lt_iff.mp hx
      exact Nat.lt_succ_of_le (rounded_le hy hc ha.le
        ((round_between hq hb (hx'.trans hmid.2)).1 hx'))
    · intro h
      by_contra! he
      obtain ⟨x,hx,hx'⟩ := exists_rat_btwn (lt_min he hmid.2)
      obtain ⟨ha,hb⟩ := lt_min_iff.mp hx'
      obtain ⟨_,_,_,hb',_,hr⟩ := hc
      have hr' := roundMono_f32 _ _ _ _ (Rat.cast_le.mp (ha.le.trans hb'))
        ((round_between hq (hmid.1.trans hx) hb).2 hx) hr
      rw [ord_unsigned hq.le,ord_unsigned hw.le] at hr'
      omega

#print axioms round_cut

end Lachesis.SpeculativeTree
