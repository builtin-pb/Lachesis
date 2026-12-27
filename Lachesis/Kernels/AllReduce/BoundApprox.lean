import Kernels.AllReduce.Spec
import Kernels.Adam.Output.Round

/-! # Approximate operations of RMSNorm

For large quotients the existing step bound applies to rescaled floats.
A common exponent shift preserves the distance in steps. -/

namespace Lachesis.AllReduce.Bound
open Lachesis.Float Lachesis.Adam
set_option maxRecDepth 4096

private theorem shift {c : ℕ} (hl : 97*2^23 ≤ c%2^31) (hu : c%2^31 < 255*2^23) :
    ∃ p, (f32.ex false p).fin = true ∧
      f32.ord p = f32.ord c - (if 0 ≤ f32.ord c then 96*2^23 else -(96*2^23)) ∧
      real32 c = real32 p * 2^96 := by
  let b := c%2^31 - 96*2^23
  let p := c%2^32 - 96*2^23
  have hp : p%2^31 = b := by dsimp [p,b]; omega
  obtain ⟨s,hc,oc,vc⟩ := f32_raw (w:=c) rfl hu
  obtain ⟨t,ht,op,vp⟩ := f32_raw hp (by dsimp [b]; omega)
  have e : s = t := by
    change c%2^32 = (if s then 2^31 else 0) + _ at hc
    change p%2^32 = (if t then 2^31 else 0) + _ at ht
    dsimp only [p,b] at ht
    cases s <;> cases t <;> first | rfl | simp only [Bool.false_eq_true,↓reduceIte] at ht hc; omega
  subst t
  refine ⟨p,by rw [vp]; rfl,?_,?_⟩
  · rw [op,oc]; dsimp only [b]; split_ifs <;> omega
  · rw [real32,real32,vc,vp,num_value,num_value,mul_assoc,mul_assoc,
      show (2:ℝ)^96 = 2^(96:ℤ) by norm_num,← zpow_add₀ (two_ne_zero : (2:ℝ) ≠ 0)]
    have hm : (if c%2^31/2^23 = 0 then 0 else 2^23) + c%2^31%2^23 =
        (if b/2^23 = 0 then 0 else 2^23) + b%2^23 := by dsimp only [b]; split_ifs <;> omega
    have hb : 1 ≤ b/2^23 := by dsimp only [b]; omega
    have hq : c%2^31/2^23 = b/2^23 + 96 := by
      have : c%2^31 = b + 2^23 * 96 := by dsimp only [b]; omega
      rw [this,Nat.add_mul_div_left _ _ (by decide)]
    have hcast : ((b/2^23 + 96 : ℕ):ℤ) - 150 = ((b/2^23 : ℕ):ℤ) - 150 + 96 := by
      push_cast; ring
    rw [hm,hq,max_eq_left (by omega),max_eq_left hb,hcast]

private theorem large_steps {c r : ℕ} (hf : (f32.ex false c).fin = true)
    (hl : 2^39 ≤ |real32 c|) (hu : |real32 c| ≤ 2^111) (hd : |f32.ord r - f32.ord c| ≤ 2) :
    (f32.ex false r).fin = true ∧ |real32 r - real32 c| ≤ 4.03/2^24 * |real32 c| := by
  have hb := f32_magnitude hf
  obtain ⟨_,_,_,vc⟩ := f32_raw rfl hb
  have hc : 98*2^23 ≤ c%2^31 ∧ c%2^31 < 254*2^23 := by
    rw [real32,vc,num_abs,Nat.cast_one,div_one] at hl hu
    constructor
    · by_contra! h
      have hn : (((if c%2^31/2^23 = 0 then 0 else 2^23) + c%2^31%2^23 : ℕ) : ℝ) ≤ 2^24 := by
        norm_cast; split <;> omega
      have hm : (2:ℝ)^((max (c%2^31/2^23) 1 : ℕ) - (150:ℤ)) ≤ 2^(-53:ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact absurd ((hl.trans (mul_le_mul hn hm (by positivity) (by positivity)))) (by norm_num)
    · by_contra! h
      rw [show max (c%2^31/2^23) 1 = 254 by omega] at hu
      have hn : (2:ℝ)^23 ≤ (((if c%2^31/2^23 = 0 then 0 else 2^23) + c%2^31%2^23 : ℕ) : ℝ) := by
        norm_cast; split <;> omega
      exact absurd ((mul_le_mul_of_nonneg_right hn (by positivity)).trans hu) (by norm_num)
  have ⟨h₁,h₂⟩ := abs_le.mp hd
  have hr : 97*2^23 ≤ r%2^31 ∧ r%2^31 < 255*2^23 ∧ (0 ≤ f32.ord r ↔ 0 ≤ f32.ord c) := by
    simp only [Fmt.ord,show f32.signMaskNat = 2^31 from rfl] at h₁ h₂ ⊢
    split_ifs at h₁ h₂ ⊢ <;> omega
  obtain ⟨p,fp,op,cp⟩ := shift (c:=c) (by omega) hb
  obtain ⟨q,_,oq,rq⟩ := shift (c:=r) hr.1 hr.2.1
  have h : |f32.ord q - f32.ord p| ≤ ↑(2:ℕ) := by
    simp only [oq,op,hr.2.2,sub_sub_sub_cancel_right]; exact hd
  rw [cp,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^96)] at hl hu
  obtain ⟨_,eh,_⟩ := f32_step_error fp (by change |real32 p| ≤ 2^41; linarith only [hu]) (by decide : 2 ≤ 2) h
  obtain ⟨_,_,_,vr⟩ := f32_raw (w:=r) rfl hr.2.1
  refine ⟨by rw [vr]; rfl,?_⟩
  rw [cp,rq,← sub_mul,abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^96)]
  change |real32 q - real32 p| ≤ ↑(2:ℕ)*(2.01/2^24) * |real32 p| + 1/2^147 at eh
  push_cast at eh
  linarith only [hl,eh]

private theorem large_div {x : ℚ} {r c : ℕ} (hc : Rounds f32 x c)
    (hd : |f32.ord r - f32.ord c| ≤ 2) (hl : 2^40 ≤ |(x:ℝ)|) (hu : |(x:ℝ)| ≤ 2^110) :
    (f32.ex false (f32.flush true r)).fin = true ∧
      |real32 (f32.flush true r) - x| ≤ 6/2^24 * |(x:ℝ)| + 1/2^125 := by
  obtain ⟨a,b,ha,hb,ra,rb⟩ := hc
  have h := f32_round_between ra rb (x:=x) (by exact_mod_cast ha) (by exact_mod_cast hb)
  have he : (ofRat x).toRat = x := by
    rw [ofRat,Ex.toRat,natAbs_div_den,zpow_zero,mul_one]
    by_cases h : x < 0
    · simp [h,abs_of_neg h]
    · simp [h,abs_of_nonneg (le_of_not_gt h)]
  have hh : |((ofRat x).toRat : ℝ)| ≤ 2^127 := by rw [he]; exact hu.trans (by norm_num)
  obtain ⟨w,hw,hf,hr,-⟩ := f32_nearest (decide (x < 0)) (n:=x.num.natAbs) (q:=0) x.den_pos hh
  obtain rfl : w = c := Option.some.inj (hw.symm.trans h)
  unfold ofRat at he
  rw [he] at hr
  have e : |real32 w - x| ≤ |(x:ℝ)| / 2^24 + 1 / 2^150 := hr.trans
    (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)))
  have m := abs_sub_abs_le_abs_sub (real32 w) (x:ℝ)
  have n := abs_sub_abs_le_abs_sub (x:ℝ) (real32 w)
  rw [abs_sub_comm] at n
  obtain ⟨fr,er⟩ := large_steps hf (by linarith only [n,e,hl]) (by linarith only [m,e,hu]) hd
  obtain ⟨ff,ef⟩ := f32_flush_error fr
  refine ⟨ff,(abs_sub_le _ (real32 r) _).trans ?_⟩
  change |real32 (f32.flush true r) - real32 r| ≤ _ at ef
  linarith only [ef,er,e,m,hl,abs_sub_le (real32 r) (real32 w) x]

theorem division {s m : ℕ} (h : Holds (.div false) true [s,width] m)
    (hx : (f32.ex false s).fin = true) (hm : |ftz32 s / 7168| ≤ 2^110) :
    (f32.ex false m).fin = true ∧
      |real32 m - ftz32 s / 7168| ≤ 6/2^24 * |ftz32 s / 7168| + 1/2^125 := by
  have hv : (f32.ex true width).toRat = 7168 := by decide +kernel
  have hw : ftz32 width = 7168 := by rw [ftz32,hv]; norm_num
  have hy : (f32.ex true width).finNZ = true := by decide +kernel
  have hl : (2:ℚ)^(-126:ℤ) ≤ |(f32.ex true width).toRat| := by rw [hv]; norm_num
  have hu : |(f32.ex true width).toRat| ≤ (2:ℚ)^(126:ℤ) := by rw [hv]; norm_num
  have fx := (ftz_input_error hx).1
  by_cases hb : |ftz32 s / 7168| ≤ 2^40
  · obtain ⟨ff,ef,_⟩ := div_error h fx hy hl hu (by rwa [hw])
    exact ⟨ff,by rwa [hw] at ef⟩
  have hbound : Fn.bound (.div false) [f32.ex true s,f32.ex true width] = some ⟨2,0,0⟩ := by
    exact ite_eq_left ⟨fx,hy,.inr hl⟩
  simp only [Holds,List.map_cons,List.map_nil,Fn.special,not_lt_of_ge hu,and_false,↓reduceIte] at h
  obtain ⟨r,rfl,hr⟩ := h.2
  obtain ⟨-,z,c,hz,hc,hd⟩ := hr _ hbound
  change |z - ftz32 s / ftz32 width| ≤ 0 + 0 * _ at hz
  rw [hw,zero_mul,add_zero,abs_nonpos_iff,sub_eq_zero] at hz
  subst z
  have eq : ftz32 s / 7168 = (((f32.ex true s).toRat / 7168 : ℚ):ℝ) := by
    rw [ftz32]; push_cast; rfl
  rw [eq] at hc hb hm ⊢
  exact large_div hc hd (le_of_not_ge hb) hm

theorem inverse_root {e q : ℕ} (h : Holds .rsqrt true [e] q)
    (hf : (f32.ex false e).fin = true) (hx : 0 < ftz32 e) (hb : (√(ftz32 e))⁻¹ ≤ 2000) :
    (f32.ex false q).fin = true ∧
      |ftz32 q - (√(ftz32 e))⁻¹| ≤ 6/2^24 * (√(ftz32 e))⁻¹ + 3/2^126 := by
  have hp : (f32.ex true e).pos = true := by
    have hfin := (ftz_input_error hf).1
    unfold ftz32 at hx
    cases hc : f32.ex true e with
    | num s n d k =>
      rw [hc,num_value] at hx
      cases s with
      | false =>
        cases n with
        | zero => simp at hx
        | succ n => rfl
      | true =>
        simp only [↓reduceIte] at hx
        exact absurd hx (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))
    | _ => rw [hc] at hfin; contradiction
  have ht : tp (-22.9) ≤ 4/2^24 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (-22.9:ℝ) ≤ -22)).trans ?_
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hs : Fn.special .rsqrt [f32.ex true e] = none := by simp [Fn.special,hp]
  simp only [Holds,List.map_cons,List.map_nil,hs] at h
  have hbound : Fn.bound .rsqrt [f32.ex true e] = some ⟨0,0,tp (-22.9)⟩ := rfl
  obtain ⟨r,rfl,hr⟩ := h.2
  obtain ⟨-,z,c,hz,hc,hd⟩ := hr _ hbound
  let v := (√(ftz32 e))⁻¹
  have hv : 0 ≤ v := by unfold v; positivity
  change |z - v| ≤ 0 + tp (-22.9) * |v| at hz
  rw [zero_add,abs_of_nonneg hv] at hz
  have he := hz.trans (mul_le_mul_of_nonneg_right ht hv)
  have hm : |z| ≤ v + 4/2^24 * v := by
    linarith only [abs_sub_abs_le_abs_sub z v,abs_of_nonneg hv,he]
  obtain ⟨ff,ef,_⟩ := hc.step (by linarith only [hm,hb]) (k:=0) (by decide) hd
  change |real32 (f32.flush true r) - z| ≤ _ at ef
  norm_num at ef
  obtain ⟨-,ew⟩ := ftz_input_error ff
  refine ⟨ff,(abs_sub_le _ (real32 (f32.flush true r)) _).trans ?_⟩
  linarith only [ew,ef,hm,he,hv,abs_sub_le (real32 (f32.flush true r)) z v]

end Lachesis.AllReduce.Bound
