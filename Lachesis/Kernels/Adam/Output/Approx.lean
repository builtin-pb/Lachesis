import Kernels.Adam.Output.Reference
import Kernels.Adam.Output.Step

/-! # The two approximate operations used by Adam -/

namespace Lachesis.Adam

open Lachesis.Float

noncomputable def ftz32 (w : Nat) : ℝ := (f32.ex true w).toRat

variable {x y w : Nat}

private theorem div_steps (h : Holds (.div false) true [x,y] w)
    (hx : (f32.ex true x).fin = true) (hy : (f32.ex true y).finNZ = true)
    (hl : (2:ℚ)^(-126:ℤ) ≤ |(f32.ex true y).toRat|)
    (hu : |(f32.ex true y).toRat| ≤ (2:ℚ)^(126:ℤ)) :
    ∃ r c, f32.flush true r = w ∧ Rounds f32 (ftz32 x / ftz32 y) c ∧
      |f32.ord r - f32.ord c| ≤ 2 := by
  have hbound : Fn.bound (.div false) [f32.ex true x,f32.ex true y] = some ⟨2,0,0⟩ := by
    exact ite_eq_left ⟨hx,hy,.inr hl⟩
  simp only [Holds,List.map_cons,List.map_nil,Fn.special, not_lt_of_ge hu, and_false, ↓reduceIte] at h
  obtain ⟨r,rfl,hr⟩ := h.2
  obtain ⟨-,z,c,hz,hc,hd⟩ := hr _ hbound
  change |z - ftz32 x / ftz32 y| ≤ 0 + 0 * _ at hz
  have hz' := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [zero_mul,add_zero] using hz))
  subst z
  exact ⟨r,c,rfl,hc,hd⟩

theorem div_error (h : Holds (.div false) true [x,y] w)
    (hx : (f32.ex true x).fin = true) (hy : (f32.ex true y).finNZ = true)
    (hl : (2:ℚ)^(-126:ℤ) ≤ |(f32.ex true y).toRat|)
    (hu : |(f32.ex true y).toRat| ≤ (2:ℚ)^(126:ℤ))
    (hb : |ftz32 x / ftz32 y| ≤ 2^40) :
    (f32.ex false w).fin = true ∧
      |real32 w - ftz32 x / ftz32 y| ≤ 6/2^24 * |ftz32 x / ftz32 y| + 1/2^125 ∧
      (0 ≤ ftz32 x / ftz32 y → 0 ≤ real32 w) := by
  obtain ⟨r,c,rfl,hc,hd⟩ := div_steps h hx hy hl hu
  obtain ⟨hf,he,hs⟩ := hc.step hb (k := 2) (by decide) hd
  refine ⟨hf,he.trans ?_,hs⟩
  gcongr
  norm_num

/-- Every word at most two steps from zero is zero or subnormal, and the result flushes. -/
theorem div_zero (h : Holds (.div false) true [x,y] w)
    (hx : (f32.ex true x).fin = true) (hy : (f32.ex true y).finNZ = true)
    (hl : (2:ℚ)^(-126:ℤ) ≤ |(f32.ex true y).toRat|)
    (hu : |(f32.ex true y).toRat| ≤ (2:ℚ)^(126:ℤ)) (hz : ftz32 x = 0) :
    ftz32 w = 0 := by
  obtain ⟨r,c,rfl,hc,hd⟩ := div_steps h hx hy hl hu
  obtain ⟨a,b,ha,hb,hca,hcb⟩ := hc
  simp only [hz,zero_div] at ha hb
  have hh := f32_round_between hca hcb (show a ≤ 0 by exact_mod_cast ha) (show 0 ≤ b by exact_mod_cast hb)
  have hc : c = 0 := (Option.some.inj (by exact hh : some 0 = some c)).symm
  subst c
  have hm : r % 2^31 ≤ 2 := by
    have ⟨h₁,h₂⟩ := abs_le.mp hd
    simp only [Fmt.ord,show f32.signMaskNat = 2^31 from rfl] at h₁ h₂
    split_ifs at h₁ h₂ <;> omega
  obtain ⟨_,_,_,he⟩ := f32_raw rfl (show r % 2^31 < 255 * 2^23 by omega)
  have hf : (f32.ex false r).fin = true := by rw [he]; rfl
  have hr := f32_flush hf
  rw [ite_eq_left (show r % 2^31 < 2^23 by omega)] at hr
  obtain ⟨s,hs⟩ := hr.2.1
  have hw := hr.1.trans hs
  have hfin : (f32.ex false (f32.flush true r)).fin = true := by rw [hw]; rfl
  have hp := (f32_flush hfin).2
  unfold ftz32
  split at hp
  · obtain ⟨neg,hneg⟩ := hp.1
    simp [hneg,Ex.toRat]
  · simp [hp,hw,Ex.toRat]

/-- The square root's special-value table preserves signed zero (S:12897–12903). -/
theorem sqrt_zero (h : Holds .sqrt true [x] w) (hf : (f32.ex false x).fin = true) (hz : ftz32 x = 0) :
    (f32.ex false w).fin = true ∧ real32 w = 0 := by
  obtain ⟨t,ht⟩ := Fmt.decode_fin hf
  obtain ⟨s,n,q,he⟩ : ∃ s n q, f32.ex true x = .num s n 1 q := by
    rw [Fmt.ex,ht]
    exact ⟨_,_,_,rfl⟩
  have hn : n = 0 := by
    have hh : |ftz32 x| = 0 := by rw [hz,abs_zero]
    rw [ftz32,he,num_abs, Nat.cast_one,div_one] at hh
    exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (by positivity))
  subst n
  have hw : w = f32.sign s := by
    simpa [Holds,he,Fn.special,Ex.pos,Ex.sqrt,Fmt.round,show f32.low = 0 from rfl] using h.2
  have hs : f32.ex false (f32.sign s) = .num s 0 1 (-149) := by cases s <;> decide +kernel
  rw [hw,real32,hs]
  simp [Ex.fin,Ex.toRat]

theorem sqrt_error (h : Holds .sqrt true [x] w) (hx : (f32.ex true x).pos = true)
    (hb : Real.sqrt (ftz32 x) ≤ 2^39) :
    (f32.ex false w).fin = true ∧
      |real32 w - Real.sqrt (ftz32 x)| ≤ 4/2^24 * Real.sqrt (ftz32 x) + 1/2^125 := by
  have hspecial : Fn.special .sqrt [f32.ex true x] = none := by simp [Fn.special,hx]
  have htp : tp (-23) = 2 / 2^24 := by
    unfold tp
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  simp only [Holds,List.map_cons,List.map_nil,hspecial] at h
  have hbound : Fn.bound .sqrt [f32.ex true x] = some ⟨0,0,2/2^24⟩ := by
    simp [Fn.bound,htp]
  obtain ⟨r,rfl,hr⟩ := h.2
  obtain ⟨-,z,c,hz,hc,hd⟩ := hr _ hbound
  let v := Real.sqrt (ftz32 x)
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  change |z - v| ≤ 0 + 2/2^24 * |v| at hz
  rw [zero_add,abs_of_nonneg hv] at hz
  have hm : |z| ≤ v + 2/2^24 * v := by
    linarith only [abs_sub_abs_le_abs_sub z v,abs_of_nonneg hv,hz]
  obtain ⟨hf,he,-⟩ := hc.step (by linarith only [hm,hb]) (k := 0) (by decide) hd
  refine ⟨hf,(abs_sub_le _ z v).trans (add_le_add he hz |>.trans ?_)⟩
  norm_num at he ⊢
  linarith only [hm,hv]

#print axioms div_error
#print axioms sqrt_error

end Lachesis.Adam
