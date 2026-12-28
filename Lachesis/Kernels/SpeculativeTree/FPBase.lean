import Kernels.SpeculativeTree.Spec
import Proofs.Kit.Value.Round.Compare

/-! # Finite `.f32` operations with gradual underflow

For a nonnegative input the sign bit is unrestricted at zero.
Division by one preserves it. The maximum after subtracting the draft
word, in contrast, always picks the positive zero. -/

namespace Lachesis.SpeculativeTree
open Lachesis.Float

set_option maxRecDepth 4096

variable {a b q : Nat}

theorem below_iff (ha : (f32.ex false a).fin) (hb : (f32.ex false b).fin) :
    below a b = true ↔ value a < value b := by
  rw [below, beq_iff_eq, f32_cmp ha hb, Option.some.injEq, compare_lt_iff_lt]
  rfl

theorem below_zero_iff (hq : (f32.ex false q).fin) : below 0 q = true ↔ 0 < value q := by
  rw [below_iff rfl hq, show value 0 = 0 from f32_zero]

theorem ex_num (ha : (f32.ex false a).fin) : ∃ s n e, f32.ex false a = .num s n 1 e := by
  obtain ⟨t, ht⟩ := Fmt.decode_fin ha
  rw [Fmt.ex, ht]
  exact ⟨_, _, _, rfl⟩

theorem fp_round {op : Arith} {p : Nat}
    (h : f32.round .rn false false (op.eval .rn [f32.ex false a, f32.ex false b]) = some p) :
    fp op a b = p :=
  f32_scalar (AluOp.gives_f32_apply op .rn false false [a,b]) h

theorem round_back (ha : (f32.ex false a).fin) :
    f32.round .rn false false (f32.ex false a) = some (a % 2^32) := by
  have h := f32_round_ex .rn (Nat.mod_lt a (by decide : 0 < 2^32))
    (by rw [f32_ex_mod]; exact ha)
  rwa [f32_ex_mod] at h

/-! Normalize an exact rational at exponent zero before applying
`mag_mono`. The two rounded integer divisions have identical remainders
up to a common positive power of two. See also Sampler's dyadic case. -/

private theorem mag_scale {n d : Nat} (s : Bool) (hn : 0 < n) (hd : 0 < d) (e : ℤ) :
    f32.mag .rn s false n d e =
      f32.mag .rn s false (n * 2 ^ e.toNat) (d * 2 ^ (-e).toNat) 0 := by
  have rint : ∀ {n d n' d' c : Nat} {k k' : ℤ}, 0 < d →
      n' * 2 ^ k'.toNat = n * 2 ^ k.toNat * 2 ^ c →
      d' * 2 ^ (-k').toNat = d * 2 ^ (-k).toNat * 2 ^ c →
      Mode.rn.rint s n d k = Mode.rn.rint s n' d' k' := by
    intro n d n' d' c k k' hd h h'
    have c0 : 0 < 2 ^ c := by positivity
    simp only [Mode.rint, h, h']
    rw [up_eq _ _ (by positivity), up_eq _ _ (by positivity)]
    simp only [Nat.mul_div_mul_right _ _ c0, Nat.mul_mod_mul_right, ← mul_assoc,
      Nat.mul_lt_mul_right c0, Nat.mul_left_inj c0.ne']
  have comp : n * 2 ^ e.toNat * 2 ^ (d.log2 + (-e).toNat) <
      d * 2 ^ (-e).toNat * 2 ^ (n.log2 + e.toNat) ↔ n * 2 ^ d.log2 < d * 2 ^ n.log2 := by
    rw [pow_add, pow_add,
      show n * 2 ^ e.toNat * (2 ^ d.log2 * 2 ^ (-e).toNat) =
        n * 2 ^ d.log2 * (2 ^ e.toNat * 2 ^ (-e).toNat) by ring,
      show d * 2 ^ (-e).toNat * (2 ^ n.log2 * 2 ^ e.toNat) =
        d * 2 ^ n.log2 * (2 ^ e.toNat * 2 ^ (-e).toNat) by ring,
      Nat.mul_lt_mul_right (by positivity)]
  simp only [Fmt.mag, Nat.log2_mul_two_pow _ _ hn.ne', Nat.log2_mul_two_pow _ _ hd.ne',
    comp, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
  have place : ∀ i : ℤ, ((n.log2 + e.toNat : Nat) : ℤ) -
      ((d.log2 + (-e).toNat : Nat) : ℤ) - i + 0 = n.log2 - (d.log2 : ℤ) - i + e := by
    intro i; omega
  rw [place]
  generalize max (_ : ℤ) _ = L
  rw [rint (n' := n * 2 ^ e.toNat) (d' := d * 2 ^ (-e).toNat) (k' := 0 - L + f32.fracWidth) hd
    (c := e.toNat + (0 - L + f32.fracWidth).toNat - (e - L + f32.fracWidth).toNat)]
  · rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
  · rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]; congr 2; omega

/-- Equal magnitudes and equal signs suffice, even when the exponents,
numerators and denominators differ. -/
theorem round_congr {n d m r : Nat} {e p : ℤ} (s : Bool) (hd : 0 < d) (hr : 0 < r)
    (h : (n : ℝ) / d * 2^e = (m : ℝ) / r * 2^p) :
    f32.round .rn false false (.num s n d e) =
      f32.round .rn false false (.num s m r p) := by
  have eq : (if n = 0 then 0 else f32.mag .rn s false n d e) =
      (if m = 0 then 0 else f32.mag .rn s false m r p) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn <;> rcases Nat.eq_zero_or_pos m with rfl | hm
    · rfl
    · simp only [Nat.cast_zero, zero_div, zero_mul] at h
      exact ((by positivity : (0:ℝ) < m/r*2^p).ne h).elim
    · simp only [Nat.cast_zero, zero_div, zero_mul] at h
      exact ((by positivity : (0:ℝ) < n/d*2^e).ne' h).elim
    rw [ite_eq_right hn.ne', ite_eq_right hm.ne', mag_scale s hn hd, mag_scale s hm hr]
    have scale (n d : Nat) (e : ℤ) :
        ((n * 2 ^ e.toNat : Nat) : ℚ) / (d * 2 ^ (-e).toNat : Nat) = n / (d : ℚ) * 2^e := by
      push_cast
      rw [mul_div_mul_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ two_ne_zero,
        Int.toNat_sub_toNat_neg]
    apply Nat.le_antisymm <;> apply mag_mono _ _ _ _ _ _ (by positivity) (by positivity)
      (by positivity) (by positivity) <;> rw [scale, scale, ← Rat.cast_le (K := ℝ)] <;>
        push_cast <;> exact le_of_eq (by first | exact h | exact h.symm)
  simp only [Fmt.round, eq]

theorem div_one_word (ha : (f32.ex false a).fin) : fp .div a 0x3f800000 = a % 2^32 := by
  apply fp_round
  rw [← round_back ha]
  obtain ⟨s,n,e,he⟩ := ex_num ha
  rw [he, show f32.ex false 0x3f800000 = .num false (2^23) 1 (-23) from rfl]
  change f32.round .rn false false (.num (s != false) (n*1) (1*2^23) (e - (-23))) = _
  rw [show (s != false) = s by cases s <;> rfl]
  apply round_congr _ (by decide) (by decide)
  rw [sub_neg_eq_add, zpow_add₀ two_ne_zero]
  norm_num; ring

theorem div_one_value (ha : (f32.ex false a).fin) : value (fp .div a 0x3f800000) = value a := by
  rw [div_one_word ha, value, f32_ex_mod]; rfl

private theorem sub_zero_word (ha : (f32.ex false a).fin) : fp .sub a 0 = a % 2^32 := by
  apply fp_round
  rw [← round_back ha]
  obtain ⟨s,n,e,he⟩ := ex_num ha
  rw [he]
  let m := min e (-149)
  let r := n * 2^(e - m).toNat
  have add : (Ex.num s n 1 e).add .rn (.num true 0 1 (-149)) = .num s r 1 m := by
    cases s <;> simp only [Ex.add, Ex.over, Bool.false_eq_true, ↓reduceIte, one_mul,
      mul_one, zero_mul, Int.ofNat_zero, mul_zero, add_zero, neg_one_mul, Int.natAbs_neg,
      Int.natAbs_natCast, r, m]
    all_goals congr 1; split <;> simp_all
    omega
  change f32.round .rn false false ((Ex.num s n 1 e).add .rn (.num true 0 1 (-149))) = _
  rw [add]
  apply round_congr _ (by decide) (by decide)
  simp only [r,Nat.cast_one,div_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero,
    show ((e - m).toNat:ℤ) + m = e by unfold m; omega]

theorem pick_sub_self (hq : (f32.ex false q).fin ∧ 0 ≤ value q) :
    fp (.pick true false 2) (fp .sub q q) 0 = 0 := by
  have he : fp .sub q q = 0 := by
    apply fp_round
    obtain ⟨s,n,e,h⟩ := ex_num hq.1
    rw [h]
    cases s <;> simp only [Arith.eval, Ex.withSign, Ex.isNeg, Ex.add, Ex.over,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, one_mul, neg_one_mul,
      add_neg_cancel, neg_add_cancel, Int.natAbs_zero] <;> rfl
  rw [he]; rfl

theorem pick_sub_zero (hq : (f32.ex false q).fin ∧ 0 ≤ value q) :
    let s := fp (.pick true false 2) (fp .sub q 0) 0
    (f32.ex false s).fin ∧ value s = value q ∧ (s = 0 ↔ value q = 0) := by
  have eq : fp (.pick true false 2) (fp .sub q 0) 0 =
      if value q = 0 then 0 else q % 2^32 := by
    rw [sub_zero_word hq.1]
    apply fp_round
    rw [f32_ex_mod]
    rcases hq.2.eq_or_lt with h | h
    · have ht := f32_zero_of_tiny (Nat.mod_lt q (by decide : 0 < 2^32))
        (by rw [f32_ex_mod]; exact hq.1) (by
          rw [f32_ex_mod, ← show value q = ((f32.ex false q).toRat:ℝ) from rfl,
            ← h, abs_zero]; norm_num)
      rw [ite_eq_left h.symm, ← f32_ex_mod q false]
      rcases ht with ht | ht <;> rw [ht] <;> rfl
    · rw [ite_eq_right h.ne']
      change f32.round .rn false false ((f32.ex false q).pick true false (f32.ex false 0)) = _
      unfold value at h
      rw [Ex.pick, f32_cmp hq.1 rfl, f32_zero, compare_gt_iff_gt.mpr h]
      · exact round_back hq.1
      · obtain ⟨_, _, _, h⟩ := ex_num hq.1
        simp [h]
  dsimp only
  rw [eq]
  split
  next h => exact ⟨rfl, f32_zero.trans h.symm, iff_of_true rfl h⟩
  next h =>
    have hv : value (q % 2^32) = value q := by rw [value, f32_ex_mod]; rfl
    exact ⟨by rw [f32_ex_mod]; exact hq.1, hv, fun he => hv.symm.trans (he ▸ f32_zero),
      fun he => (h he).elim⟩

end Lachesis.SpeculativeTree
