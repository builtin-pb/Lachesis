import Kernels.FA4Backward.Accounting
import Proofs.Kit.Value.Round.Compare

/-!
# The preprocess dot product

Each lane takes eight fused steps. Four more levels sum pairs of lanes.
Charge relative error by the longest path, absolute error by the number of
roundings. The argument includes subnormal inputs and does not use the LSE.
-/

namespace Lachesis.Backward
open FA4Causal (G value charge)
open Lachesis.Float (bf16 f32 Fmt num_abs num_value)
open Finset (range)

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

local notation "v[" x "]" => value f32 x

namespace Dot

-- The grid argument from Kernels/AllReduce/BoundRound.wide_exact, without
-- the subsequent FTZ used by that kernel.
private theorem wide_exact {x : ℕ} (hx : (bf16.ex false x).fin = true) (hb : |value bf16 x| ≤ 2^120) :
    ∃ w, f32.round .rn false false (bf16.ex false x) = some w ∧
      (f32.ex false w).fin = true ∧ value f32 w = value bf16 x := by
  obtain ⟨t,ht⟩ := Fmt.decode_fin hx
  have hsig : t.sig.natAbs < 2^8 ∧ -133 ≤ t.exp - (t.frac:ℤ) := by
    let v := bf16.model x
    have hf : v.fracField < 2^7 := v.fracField_lt_pow2
    rw [Fmt.decode] at ht
    dsimp only at ht
    split at ht
    · contradiction
    obtain rfl := Option.some.inj ht
    change (if v.signBit then -((if v.expField == 0 then 0 else 2^7) + (v.fracField : ℤ))
        else (if v.expField == 0 then 0 else 2^7) + (v.fracField : ℤ)).natAbs < 2^8 ∧
      -133 ≤ ((max v.expField 1 : Nat):ℤ) - 127 - 7
    split_ifs <;> omega
  have ex : bf16.ex false x = .num (bf16.model x).signBit t.sig.natAbs 1 (t.exp - t.frac) := by rw [Fmt.ex,ht]; rfl
  rw [value,ex,num_abs,Nat.cast_one,div_one] at hb
  unfold value
  rw [ex,num_value]
  generalize (bf16.model x).signBit = s
  generalize t.sig.natAbs = n at hsig hb ⊢
  generalize t.exp - (t.frac:ℤ) = q at hsig hb ⊢
  obtain ⟨L,hl,hi,lo,r,hr,hm⟩ := f32.grid_rn s n (by decide : 0 < 1) q
  rw [Nat.cast_one,div_one] at hi lo hr
  have room : (n:ℝ)*2^q ≤ (2*2^f32.fracWidth-1) * 2^((f32.exponentBias:ℤ)-f32.fracWidth) := by
    refine hb.trans ?_
    change (2:ℝ)^120 ≤ (2*2^23-1) * 2^(104:ℤ)
    norm_num
  obtain ⟨hu,hn,htop⟩ := Fmt.rn_fits (.inr (.inr rfl)) room hl hi lo hr
  obtain ⟨hf,hv⟩ := Fmt.ex_place (.inr (.inr rfl)) s hl hu hn htop
  refine ⟨_,by simp [Fmt.round,hm,htop,show f32.low = 0 from rfl],hf,hv.trans ?_⟩
  have low : L ≤ q+23 := by
    rcases hl.eq_or_lt with h|h
    · change (1:ℤ)-127 = L at h; omega
    have := (lo h).trans_lt (mul_lt_mul_of_pos_right (show (n:ℝ) < 2^(8:ℤ) by exact_mod_cast hsig.1) (by positivity : (0:ℝ) < 2^q))
    rw [← zpow_add₀ two_ne_zero] at this
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp this
    omega
  obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr low)
  have eq : r = n*2^k := by
    rw [mul_assoc,← zpow_add₀ two_ne_zero,show q+((f32.fracWidth:ℤ)-L) = k by rw [← hk]; change q+(23-L) = _; ring,zpow_natCast] at hr
    have : |((r:ℤ)-(n*2^k:ℕ):ℤ)| < 1 := by
      rw [← Int.cast_lt (R := ℝ)]
      push_cast
      linarith
    have := Int.abs_lt_one_iff.mp this
    omega
  rw [eq,mul_assoc,Nat.cast_one,div_one,Nat.cast_mul,mul_assoc,Nat.cast_pow,Nat.cast_ofNat,
    ← zpow_natCast,← zpow_add₀ two_ne_zero]
  congr 3
  change (k:ℤ)+(L-23) = q
  omega

private theorem widen {x w : Nat} (h : Widen x w) (hx : (bf16.ex false x).fin)
    (hb : |value bf16 x| ≤ 8) : (f32.ex false w).fin ∧ v[w] = value bf16 x := by
  obtain ⟨y, hr, hf, he⟩ := wide_exact hx (hb.trans (by norm_num))
  have hw : w = y := by
    simpa [Widen, AluOp.gives, AluOp.apply, AluOp.unspec, AluOp.lanes, CvtSrc.ex, cvtFtz, hr] using h
  rw [hw]
  exact ⟨hf, he⟩

/-- `d` rounded levels, `n` rounded operations, exact sum `x` and sum
of absolute products `M`. -/
private structure Estimate (d n : Nat) (x M : ℝ) (w : Nat) : Prop where
  finite : (f32.ex false w).fin
  exact_abs : |x| ≤ M
  mass : M ≤ 64 * n
  error : |v[w] - x| ≤ (1.01 * d / 2^24) * M + n / 2^149

namespace Estimate

variable {d n m a b w : Nat} {x y M N : ℝ}

private theorem rounded (hd : d ≤ 11) (hn : n ≤ 142) (hx : |x| ≤ M)
    (hm : M ≤ 64 * ((n : ℝ) + 1))
    (prior : |y - x| ≤ (1.01 * d / 2^24) * M + n / 2^149)
    (op : |y| ≤ 2^120 → (f32.ex false w).fin ∧
      |v[w] - y| ≤ max (|y| / 2^24) (1 / 2^150)) :
    Estimate (d+1) (n+1) x M w := by
  have hd' : (d : ℝ) ≤ 11 := by exact_mod_cast hd
  have hn' : (n : ℝ) ≤ 142 := by exact_mod_cast hn
  have hM := (abs_nonneg x).trans hx
  have hy : |y| ≤ 1.01 * M + 1 / 2^126 := by
    linarith only [mul_le_mul_of_nonneg_right hd' hM, hn', prior, hx, hM,
      abs_sub_abs_le_abs_sub y x]
  obtain ⟨hf, he⟩ := op (by linarith only [hy, hm, hn'])
  have he' : |v[w] - y| ≤ |y| / 2^24 + 1 / 2^150 :=
    he.trans (max_le_add_of_nonneg (by positivity) (by positivity))
  refine ⟨hf, hx, by simpa using hm, ?_⟩
  push_cast
  linarith only [he', hy, prior, abs_sub_le v[w] y x]

private theorem zero : Estimate 0 0 0 0 0 := by
  have hz : v[0] = 0 := Float.f32_zero
  exact ⟨rfl, by simp, by simp, by simp [hz]⟩

private theorem fma {l r : Nat} (h : Estimate d n x M a)
    (hl : (f32.ex false l).fin) (hr : (f32.ex false r).fin)
    (hp : |v[l] * v[r]| ≤ 64) (hg : G .fma [l,r,a] w)
    (hd : d ≤ 11) (hn : n ≤ 142) :
    Estimate (d+1) (n+1) (x + v[l] * v[r]) (M + |v[l] * v[r]|) w := by
  refine rounded (y := v[l] * v[r] + v[a]) hd hn
    ((abs_add_le _ _).trans (add_le_add h.exact_abs le_rfl))
    (by linarith only [h.mass, hp]) ?_ (Float.f32_fma hg hl hr h.finite)
  rw [add_comm (v[l] * v[r]), add_sub_add_right_eq_sub]
  linarith only [h.error, mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (abs_nonneg (v[l] * v[r]))]

private theorem add (ha : Estimate d n x M a) (hb : Estimate d m y N b)
    (hg : G .add [b,a] w) (hd : d ≤ 11) (hn : n+m ≤ 142) :
    Estimate (d+1) (n+m+1) (x+y) (M+N) w := by
  refine rounded (y := v[b] + v[a]) hd hn
    ((abs_add_le _ _).trans (add_le_add ha.exact_abs hb.exact_abs))
    (by push_cast; linarith only [ha.mass, hb.mass]) ?_ ?_
  · rw [add_comm v[b], add_sub_add_comm]
    push_cast
    linarith only [ha.error, hb.error, abs_add_le (v[a] - x) (v[b] - y)]
  · intro h
    obtain ⟨hf, he, _⟩ := Float.f32_add hg hb.finite ha.finite h
    exact ⟨hf, he⟩

end Estimate

/-- At the base lane of an aligned group the XOR addresses the first
lane of its upper half. Only these edges lead to the returned lane. -/
private theorem partner : ∀ s : Fin 4, ∀ z : Fin 16, 2^(s.val+1) ∣ z.val →
    z.val ^^^ 2^s.val = z.val + 2^s.val := by decide +kernel

private theorem split_sum (p : Nat → ℝ) (z s : Nat) :
    ∑ e ∈ range (8*2^(s+1)), p (8*z+e) =
      (∑ e ∈ range (8*2^s), p (8*z+e)) +
      ∑ e ∈ range (8*2^s), p (8*(z+2^s)+e) := by
  rw [show 8*2^(s+1) = 8*2^s + 8*2^s by rw [pow_succ]; omega, Finset.sum_range_add]
  simp only [Nat.mul_add, Nat.add_assoc]

private theorem butterfly (p : Nat → ℝ) (stage : Nat → Nat → Nat)
    (base : ∀ z < 16, Estimate 8 8 (∑ e ∈ range 8, p (8*z+e))
      (∑ e ∈ range 8, |p (8*z+e)|) (stage 0 z))
    (rounds : ∀ s < 4, ∀ z < 16, G .add [stage s (z ^^^ 2^s), stage s z] (stage (s+1) z)) :
    Estimate 12 143 (∑ e ∈ range 128, p e) (∑ e ∈ range 128, |p e|) (stage 4 0) := by
  have group (s : Nat) (hs : s ≤ 4) (z : Nat) (hz : z+2^s ≤ 16) (ha : 2^s ∣ z) :
      Estimate (8+s) (9*2^s-1) (∑ e ∈ range (8*2^s), p (8*z+e))
        (∑ e ∈ range (8*2^s), |p (8*z+e)|) (stage s z) := by
    induction s generalizing z with
    | zero =>
      rw [pow_zero] at hz
      exact base z (by omega)
    | succ s ih =>
      have hs' : s < 4 := by omega
      have hp : 2^s ≤ 2^3 := Nat.pow_le_pow_right (by decide) (by omega)
      have hpos := Nat.two_pow_pos s
      have hz' : z < 16 := by have := Nat.two_pow_pos (s+1); omega
      have step := rounds s hs' z hz'
      have pair : z ^^^ 2^s = z + 2^s := partner ⟨s, hs'⟩ ⟨z, hz'⟩ ha
      rw [pair] at step
      rw [pow_succ] at hz ha
      have hd : 2^s ∣ z := dvd_trans (dvd_mul_right _ _) ha
      have lo := ih (by omega) z (by omega) hd
      have hi := ih (by omega) (z + 2^s) (by omega) (dvd_add hd (dvd_refl _))
      rw [split_sum p z s, split_sum (fun i => |p i|) z s,
        show 9*2^(s+1)-1 = 9*2^s-1 + (9*2^s-1) + 1 by rw [pow_succ]; omega]
      exact Estimate.add lo hi step (by change 8+s ≤ 11; omega) (by omega)
  simpa only [Nat.mul_zero, Nat.zero_add] using! group 4 (by decide) 0 (by decide) (dvd_zero _)

private theorem product_le {x y : ℝ} (hx : |x| ≤ 8) (hy : |y| ≤ 8) : |x*y| ≤ 64 := by
  rw [abs_mul]
  exact (mul_le_mul hx hy (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem charge_abs (x : ℝ) : |x| ≤ charge x := by
  unfold charge
  split
  · rename_i h; simp [h]
  · exact le_max_left ..

private theorem finish {g o : Nat → ℝ} {w : Nat}
    (hg : ∀ e < 128, |g e| ≤ 8) (ho : ∀ e < 128, |o e| ≤ 8)
    (est : Estimate 12 143 (∑ e ∈ range 128, g e * o e) (∑ e ∈ range 128, |g e * o e|) w) :
    (f32.ex false w).fin ∧ |v[w]| ≤ 8193 ∧
      |v[w] - (∑ e ∈ range 128, g e * o e)| ≤ 13*u*size g o + 1 / 2^134 := by
  have hs : ∑ e ∈ range 128, |g e * o e| ≤ size g o := by
    refine le_trans ?_ (le_max_right ..)
    apply Finset.sum_le_sum
    intro e _
    rw [abs_mul]
    exact mul_le_mul (charge_abs _) (charge_abs _) (abs_nonneg _)
      ((abs_nonneg _).trans (charge_abs _))
  have hm : ∑ e ∈ range 128, |g e * o e| ≤ 8192 := by
    calc
      _ ≤ ∑ _e ∈ range 128, (64:ℝ) := Finset.sum_le_sum fun e he =>
        product_le (hg e (Finset.mem_range.mp he)) (ho e (Finset.mem_range.mp he))
      _ = 8192 := by norm_num
  have he := est.error
  push_cast at he
  refine ⟨est.finite, ?_, ?_⟩
  · linarith only [he, hm, est.exact_abs, abs_sub_abs_le_abs_sub v[w] (∑ e ∈ range 128, g e * o e)]
  · unfold u
    linarith only [he, hs, (abs_nonneg _).trans est.exact_abs]

end Dot

/-- Each prepared row's dot product from the sixteen FMA chains and
the four shuffle levels. No finiteness premise on the saved log or on
the resulting dot word. -/
theorem Prepared.dot_error {c : Call} {a : Front.KLaunch} {T : Table} {b h i : Nat}
    (H : Prepared c a T b h i) (hg : Small c a .g b h i 8) (ho : Small c a .o b h i 8) :
    let g := number c a .g b h i
    let o := number c a .o b h i
    let d := T.dot b h i
    (f32.ex false d).fin ∧ |v[d]| ≤ 8193 ∧
      |v[d] - (∑ e ∈ range 128, g e * o e)| ≤ 13*u*size g o + 1 / 2^134 := by
  intro g o d
  let p := fun e => g e * o e
  obtain ⟨-, lane, stage, hl, ha, hw⟩ := H
  refine Dot.finish (g := g) (o := o) (w := d) (fun e he => (hg e he).2) (fun e he => (ho e he).2) ?_
  unfold d
  rw [← hw]
  refine Dot.butterfly p stage ?_ ha
  intro z hz
  obtain ⟨h0, h1, hs⟩ := hl z hz
  rw [h1]
  have chain (t : Nat) (ht : t ≤ 8) :
      Dot.Estimate t t (∑ j ∈ range t, p (8*z+j)) (∑ j ∈ range t, |p (8*z+j)|) (lane z t) := by
    induction t with
    | zero => simpa only [h0, Finset.sum_range_zero] using Dot.Estimate.zero
    | succ t ih =>
      have hi : 8*z+t < 128 := by omega
      obtain ⟨x, y, hx, hy, hfma⟩ := hs t (by omega)
      obtain ⟨fx, bx⟩ := ho _ hi
      obtain ⟨fy, by'⟩ := hg _ hi
      obtain ⟨wx, ex⟩ := Dot.widen hx fx bx
      obtain ⟨wy, ey⟩ := Dot.widen hy fy by'
      have ep : v[x] * v[y] = p (8*z+t) := by rw [ex, ey, mul_comm]; rfl
      have bp : |v[x] * v[y]| ≤ 64 := by rw [ep]; exact Dot.product_le by' bx
      have cur := Dot.Estimate.fma (ih (by omega)) wx wy bp hfma (by omega) (by omega)
      rw [ep] at cur
      simp only [Finset.sum_range_succ]
      exact cur
  exact chain 8 le_rfl

end Lachesis.Backward

#print axioms Lachesis.Backward.Prepared.dot_error
