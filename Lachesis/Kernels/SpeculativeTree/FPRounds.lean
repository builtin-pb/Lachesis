import Kernels.SpeculativeTree.FP
import Proofs.Kit.ApproxTotal

/-! # The real experiment at a rational coin

The model brackets a real by rational endpoints. At a rational between
them the rounded order is forced by monotonicity. For a nonnegative
input even the sign of zero is determined by the upper endpoint. -/

namespace Lachesis.SpeculativeTree
open Lachesis.Float

set_option maxRecDepth 4096

variable {a b w : Nat} {x : ℚ}

theorem unsigned_ex (ha : a < 0x7f800000) : ∃ n e, f32.ex false a = .num false n 1 e :=
  ⟨_, _, Fmt.ex_fields (f := f32) (x := a) (s := false) (e := a/2^23) (r := a%2^23)
    (.inr (.inr rfl)) (by change a/2^23 < 255; omega) (by change a%2^23 < 2^23; omega)
      (by change a%2^32 = 0 + (a/2^23*2^23+a%2^23); omega)⟩

theorem unsigned_fin (ha : a < 0x7f800000) : (f32.ex false a).fin ∧ 0 ≤ value a := by
  obtain ⟨n,e,he⟩ := unsigned_ex ha
  rw [value, he, num_value]
  exact ⟨rfl, by simp; positivity⟩

theorem unsigned_round {n d : Nat} {e : ℤ}
    (hw : f32.round .rn false false (.num false n d e) = some w) : w ≤ 0x7f800000 := by
  simp only [Fmt.round, show f32.low = 0 from rfl, pow_zero,mul_one,Option.map_id',
    show f32.sign false = 0 from rfl, zero_add, show f32.maxFin = 0x7f7fffff from rfl,
    show f32.inf false = some 0x7f800000 from rfl] at hw
  split_ifs at hw <;> cases hw <;> omega

theorem rat_unsigned (hx : 0 ≤ x) (hw : f32.round .rn false false (ofRat x) = some w) :
    w ≤ 0x7f800000 := by
  simp only [ofRat,decide_eq_false hx.not_gt] at hw
  exact unsigned_round hw

theorem scale_nonneg {n total : Nat} {u : Fin (n+1) → ℝ}
    (h : 0 ≤ value total * u (Fin.last n)) : ¬below ((ideal u).scale total) 0 := by
  let S := {w | Rounds f32 (value total * u (Fin.last n)) w}
  have hS : sInf S ≤ 0x7f800000 := by
    rcases S.eq_empty_or_nonempty with he | he
    · rw [he, Nat.sInf_empty]; omega
    obtain ⟨_,b,_,hb,_,hw⟩ := Nat.sInf_mem he
    exact rat_unsigned (by exact_mod_cast h.trans hb) hw
  change ¬below (sInf S) 0
  rcases hS.eq_or_lt with hS | hS
  · rw [hS]; decide +kernel
  rw [below_iff (unsigned_fin hS).1 rfl, show value 0 = 0 from f32_zero]
  exact (unsigned_fin hS).2.not_gt

theorem ord_unsigned (ha : a ≤ 0x7f800000) : f32.ord a = (a:ℤ) := by
  simp only [Fmt.ord,show f32.signMaskNat = 2^31 from rfl]
  rw [ite_eq_right (by omega),Nat.mod_eq_of_lt (by omega)]

theorem rounds_rat (hx : 0 ≤ x) (hw : f32.round .rn false false (ofRat x) = some w) :
    sInf {p | Rounds f32 (x:ℝ) p} = w := by
  have hs : {p | Rounds f32 (x:ℝ) p} = {w} := by
    ext p
    exact ⟨fun ⟨l,r,hl,hr,h₁,h₂⟩ => by
      have hlo := roundMono_f32 l x p w (by exact_mod_cast hl) h₁ hw
      have hhi := roundMono_f32 x r w p (by exact_mod_cast hr) hw h₂
      have h := hlo.antisymm hhi
      rw [ord_unsigned (rat_unsigned (by exact_mod_cast (show (0:ℝ) ≤ r from
        (Rat.cast_nonneg.mpr hx).trans hr)) h₂),ord_unsigned (rat_unsigned hx hw)] at h
      exact Int.ofNat_inj.mp h, by
        rintro rfl
        exact ⟨x, x, le_rfl, le_rfl, hw, hw⟩⟩
  rw [hs,csInf_singleton]

theorem mag_rat (hx : 0 ≤ x) : (x.num.natAbs : ℝ) / x.den = (x : ℝ) := by
  have h := congrArg (fun z : ℚ => (z:ℝ)) ((natAbs_div_den x).trans (abs_of_nonneg hx))
  simpa using h

theorem mul_real (ha : ∃ n e, f32.ex false a = .num false n 1 e) (hb : b < 0x7f800000) :
    fp .mul a b = sInf {w | Rounds f32 (value a * value b) w} := by
  let x := (f32.ex false a).toRat * (f32.ex false b).toRat
  have hx : 0 ≤ x := by
    apply Rat.cast_nonneg (K := ℝ) |>.mp
    unfold x; rw [Rat.cast_mul]
    apply mul_nonneg _ (unsigned_fin hb).2
    obtain ⟨n,e,he⟩ := ha
    rw [he, num_value]; simp; positivity
  obtain ⟨p,hp⟩ := Fmt.round_fin (f := f32) (.inr rfl) (e := ofRat x) rfl
  have eq : value a * value b = (x:ℝ) := by unfold x value; rw [Rat.cast_mul]
  rw [eq, rounds_rat hx hp]
  apply fp_round
  obtain ⟨n,e,he⟩ := ha
  obtain ⟨m,r,hr⟩ := unsigned_ex hb
  rw [he,hr,← hp]
  simp only [ofRat,decide_eq_false hx.not_gt]
  change f32.round .rn false false (.num false (n*m) 1 (e+r)) = _
  apply round_congr _ (by decide) x.den_pos
  rw [mag_rat hx, ← eq, value, value, he, hr, num_value, num_value]
  simp [zpow_add₀ (two_ne_zero : (2:ℝ) ≠ 0)]
  ring

end Lachesis.SpeculativeTree
