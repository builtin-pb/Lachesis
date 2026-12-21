import Proofs.FA4.Invariance.Arithmetic
import Proofs.Kit.Value.Round.Flush

/-!
# Equality across the correction ballot

Multiplying a finite accumulator by one preserves its original word.
This includes subnormals and both signs of zero.
-/

namespace Lachesis.FA4.Out.Exact

open Lachesis.Float (f32 Fmt Ex)
open Softmax (single)

private theorem mag_one (s : Bool) (b : Nat) :
    let n := (if b/2^23 = 0 then 0 else 2^23) + b%2^23
    let q : ℤ := (max (b/2^23) 1 : Nat) - (150:ℤ)
    (if n * 2^23 = 0 then 0 else f32.mag .rn s false (n*2^23) 1 (q + (-23))) = b := by
  intro n q
  by_cases hz : n * 2^23 = 0
  · rw [ite_eq_left hz]
    unfold n at hz
    split at hz <;> omega
  have hl := Nat.log2_self_le hz
  have hu : (n*2^23).log2 < 47 := by
    by_contra! h
    have ht := (Nat.le_log2 hz).mp h
    unfold n at ht
    split at ht <;> omega
  have hlead : max (((n*2^23).log2 : ℤ) + (q + (-23))) (-126) = q + 23 := by
    by_cases he : b/2^23 = 0
    · unfold q; omega
    have : 46 ≤ (n*2^23).log2 := (Nat.le_log2 hz).mpr (by unfold n; rw [ite_eq_right he]; omega)
    unfold q; omega
  have hk : q + (-23) - (q + 23) + 23 = -23 := by omega
  have hd : n * 2^23 / 2^23 = n := Nat.mul_div_cancel _ (by decide)
  have hm : n * 2^23 % 2^23 = 0 := Nat.mul_mod_left _ _
  simp only [hz,↓reduceIte,Fmt.mag,Float.Mode.rint,show f32.fracWidth = 23 from rfl,
    show f32.exponentBias = 127 from rfl,show (1 : Nat).log2 = 0 from rfl,
    Nat.cast_ofNat,Nat.cast_zero,pow_zero,mul_one,one_mul,hl.not_gt,sub_zero,
    Bool.false_eq_true,Bool.false_and,show (1 : ℤ) - 127 = -126 from rfl,hlead,hk,
    show (-23:ℤ).toNat = 0 from rfl,show (-(-23 : ℤ)).toNat = 23 from rfl,hd,hm,
    bne_self_eq_false,Bool.toNat_false,add_zero]
  unfold q n
  split <;> omega

set_option maxRecDepth 4096 in
theorem one {x y : Nat} (h : (single .mul).gives [x,0x3f800000] y)
    (hw : x < 2^32) (hf : (f32.ex false x).fin = true) : y = x := by
  apply Float.f32_scalar h
  have hm := Float.f32_magnitude hf
  obtain ⟨s,hs,-,he⟩ := Float.f32_raw rfl hm
  have hb : x%2^31 ≤ f32.maxFin := by change x%2^31 ≤ 2139095039; omega
  rw [Nat.mod_eq_of_lt hw] at hs
  simp only [List.map_cons,List.map_nil,Float.Arith.eval,he,
    show f32.ex false 0x3f800000 = .num false (2^23) 1 (-23) from rfl,
    Ex.mul,mul_one,show (s != false) = s by cases s <;> rfl,Fmt.round,mag_one,ite_eq_left hb,← hs,
    show f32.low = 0 from rfl,pow_zero,Option.map_id']

theorem mul {x y x' y' u v : Nat}
    (h : (single .mul).gives [x,y] u) (h' : (single .mul).gives [x',y'] v)
    (hx : f32.ex false x = f32.ex false x') (hy : f32.ex false y = f32.ex false y')
    (hf : (f32.ex false x).fin = true) (hg : (f32.ex false y).fin = true) : u = v := by
  have hn : ((f32.ex false x).mul (f32.ex false y)).fin = true := by
    revert hf hg
    cases f32.ex false x <;> cases f32.ex false y <;> simp [Ex.fin,Ex.mul]
  obtain ⟨w,hw⟩ := Float.Fmt.round_fin (.inr rfl) hn
  refine (Float.f32_scalar h (p:=w) hw).trans (Float.f32_scalar h' ?_).symm
  rwa [hx,hy] at hw

theorem carry {w a x y : Nat} (hw : w < 2^32) (hf : (f32.ex false w).fin = true)
    (ha : (f32.ex false a).fin = true)
    (h : (a = 0x3f800000 ∧ x = w) ∨ (single .mul).gives [w,a] x)
    (h' : (a = 0x3f800000 ∧ y = w) ∨ (single .mul).gives [w,a] y) : x = y := by
  rcases h with ⟨rfl,rfl⟩|h <;> rcases h' with ⟨ha',rfl⟩|h'
  · rfl
  · exact (one h' hw hf).symm
  · subst a; exact one h hw hf
  · exact mul h h' rfl rfl hf ha

#print axioms carry

end Lachesis.FA4.Out.Exact
