import Proofs.Kit.Value.Round.Grid

/-!
# Nearest rounding with gradual underflow

Keep the maximum of two allowances. Only the first is needed at a
normal input, only the second below the least normal. In particular
the final conversion to half need not pay both.
-/

namespace Lachesis.Float

variable {f : Fmt} {x : ℝ} {L : ℤ} {r : Nat}

theorem Fmt.grid_rn (f : Fmt) (s : Bool) (n : Nat) {d : Nat} (hd : 0 < d) (q : ℤ) :
    let a := (n : ℝ)/d * 2^q
    ∃ L : ℤ, 1-(f.exponentBias : ℤ) ≤ L ∧ a < 2^(L+1) ∧
      (1-(f.exponentBias : ℤ) < L → (2:ℝ)^L ≤ a) ∧
      ∃ r : Nat, |(r : ℝ) - a * 2^((f.fracWidth:ℤ)-L)| ≤ 1/2 ∧
        (if n = 0 then 0 else f.mag .rn s false n d q) = ((L+f.exponentBias-1)*2^f.fracWidth+r).toNat := by
  by_cases hn : n = 0
  · subst n
    refine ⟨1-(f.exponentBias:ℤ),le_rfl,?_,fun h => (lt_irrefl _ h).elim,0,?_,?_⟩
    · simp; positivity
    · norm_num
    · simp
  obtain ⟨L,hl,hi,lo,r,hr,he,-⟩ := f.grid s (Nat.pos_of_ne_zero hn) hd q
  exact ⟨L,hl,hi,lo,r,hr,by rw [ite_eq_right hn,he]⟩

theorem Fmt.rn_fits (hf : f = f16 ∨ f = bf16 ∨ f = f32)
    (hb : x ≤ (2*2^f.fracWidth-1) * 2^((f.exponentBias:ℤ)-f.fracWidth))
    (hl : 1-(f.exponentBias : ℤ) ≤ L) (hi : x < 2^(L+1))
    (lo : 1-(f.exponentBias : ℤ) < L → (2:ℝ)^L ≤ x)
    (hr : |(r : ℝ) - x * 2^((f.fracWidth:ℤ)-L)| ≤ 1/2) :
    r ≤ 2*2^f.fracWidth ∧ (1-(f.exponentBias : ℤ) < L → 2^f.fracWidth ≤ r) ∧
      ((L+f.exponentBias-1)*2^f.fracWidth+r).toNat ≤ f.maxFin := by
  have hs := abs_le.mp hr
  have hplace : L ≤ f.exponentBias := by
    have hpos : 0 < f.exponentBias := by rcases hf with rfl|rfl|rfl <;> decide
    by_contra! h
    have h₁ : (2:ℝ)^((f.exponentBias:ℤ)+1) ≤ x :=
      (zpow_le_zpow_right₀ (by norm_num) h).trans (lo (by omega))
    have h₂ : (2:ℝ)^((f.exponentBias:ℤ)+1) =
        2*2^f.fracWidth * 2^((f.exponentBias:ℤ)-f.fracWidth) := by
      rw [mul_assoc,← zpow_natCast,← zpow_add₀ two_ne_zero,add_sub_cancel,
        zpow_add₀ two_ne_zero,zpow_one,mul_comm]
    rw [h₂] at h₁
    linarith [show 0 < (2:ℝ)^((f.exponentBias:ℤ)-f.fracWidth) by positivity]
  have hu : r ≤ 2*2^f.fracWidth := by
    have h := mul_lt_mul_of_pos_right hi (by positivity : (0:ℝ) < 2^((f.fracWidth:ℤ)-L))
    rw [← zpow_add₀ two_ne_zero,show L+1+((f.fracWidth:ℤ)-L) = (f.fracWidth:ℤ)+1 by ring,
      zpow_add₀ two_ne_zero,zpow_natCast,zpow_one] at h
    by_contra! hh
    have : (2:ℝ)*2^f.fracWidth+1 ≤ r := by exact_mod_cast (Nat.succ_le_of_lt hh)
    linarith
  refine ⟨hu,?_,?_⟩
  · intro h
    have ht := mul_le_mul_of_nonneg_right (lo h) (by positivity : (0:ℝ) ≤ 2^((f.fracWidth:ℤ)-L))
    rw [← zpow_add₀ two_ne_zero,add_sub_cancel,zpow_natCast] at ht
    by_contra! hh
    have : (r:ℝ)+1 ≤ 2^f.fracWidth := by exact_mod_cast (Nat.succ_le_of_lt hh)
    linarith
  · have top : L = f.exponentBias → r < 2*2^f.fracWidth := by
      rintro rfl
      have h := mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ 2^((f.fracWidth:ℤ)-f.exponentBias))
      rw [mul_assoc,← zpow_add₀ two_ne_zero,sub_add_sub_cancel,sub_self,zpow_zero,mul_one] at h
      exact_mod_cast (by linarith : (r:ℝ) < 2*2^f.fracWidth)
    rcases hf with rfl|rfl|rfl
    · simp only [show f16.exponentBias = 15 from rfl,show f16.fracWidth = 10 from rfl,
        show f16.maxFin = 31743 from rfl] at *
      omega
    · simp only [show bf16.exponentBias = 127 from rfl,show bf16.fracWidth = 7 from rfl,
        show bf16.maxFin = 32639 from rfl] at *
      omega
    · simp only [show f32.exponentBias = 127 from rfl,show f32.fracWidth = 23 from rfl,
        show f32.maxFin = 2139095039 from rfl] at *
      omega

private theorem unscale (p b : Nat)
    (hl : 1-(b : ℤ) ≤ L) (lo : 1-(b : ℤ) < L → (2:ℝ)^L ≤ x)
    (hr : |(r:ℝ) - x * 2^((p:ℤ)-L)| ≤ 1/2) :
    |(r:ℝ) * 2^(L-p) - x| ≤ max (x / 2^(p+1)) (2^(-(b:ℤ)-p)) := by
  have h := mul_le_mul_of_nonneg_right hr (by positivity : (0:ℝ) ≤ 2^(L-p))
  rw [← abs_of_pos (by positivity : (0:ℝ) < 2^(L-p)),← abs_mul,sub_mul,mul_assoc,
    ← zpow_add₀ two_ne_zero,sub_add_sub_cancel,sub_self,zpow_zero,mul_one,abs_of_pos (by positivity : (0:ℝ) < 2^(L-p))] at h
  refine h.trans ?_
  rw [show (1:ℝ)/2 * 2^(L-p) = (2:ℝ)^(L-1-p) by
    rw [show L-1-(p:ℤ) = L-p-1 by ring,zpow_sub₀ two_ne_zero (L-p) 1,zpow_one]; ring]
  rcases hl.eq_or_lt with rfl|h
  · rw [show 1-(b:ℤ)-1-p = -(b:ℤ)-(p:ℤ) by ring]
    exact le_max_right ..
  · refine le_trans ?_ (le_max_left ..)
    rw [show L-1-(p:ℤ) = L-((p+1:Nat):ℤ) by omega,zpow_sub₀ two_ne_zero,zpow_natCast]
    exact div_le_div_of_nonneg_right (lo h) (by positivity)

theorem num_value (s : Bool) (n d : Nat) (q : ℤ) :
    ((Ex.num s n d q).toRat : ℝ) = (if s then -1 else 1) * ((n:ℝ)/d * 2^q) := by
  cases s <;> simp [Ex.toRat]

theorem num_abs (s : Bool) (n d : Nat) (q : ℤ) :
    |((Ex.num s n d q).toRat : ℝ)| = (n:ℝ)/d * 2^q := by
  rw [num_value,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)/d * 2^q)]
  cases s <;> simp

theorem Fmt.nearest (hf : f = f16 ∨ f = bf16 ∨ f = f32) (s : Bool) {n d : Nat} {q : ℤ} (hd : 0 < d)
    (hb : |((Ex.num s n d q).toRat : ℝ)| ≤ (2*2^f.fracWidth-1) * 2^((f.exponentBias:ℤ)-f.fracWidth)) :
    let y := ((Ex.num s n d q).toRat : ℝ)
    ∃ w, f.round .rn false false (.num s n d q) = some w ∧ (f.ex false w).fin = true ∧
      |((f.ex false w).toRat : ℝ) - y| ≤ max (|y| / 2^(f.fracWidth+1)) (2^(-(f.exponentBias:ℤ)-f.fracWidth)) ∧
      (0 ≤ y → 0 ≤ ((f.ex false w).toRat : ℝ)) := by
  dsimp only
  rw [num_abs] at hb
  obtain ⟨L,hl,hi,lo,r,hr,he⟩ := f.grid_rn s n hd q
  obtain ⟨hu,hn,hm⟩ := Fmt.rn_fits hf hb hl hi lo hr
  obtain ⟨hw,hv⟩ := Fmt.ex_place hf s hl hu hn hm
  refine ⟨_,?_,hw,?_,?_⟩
  · rw [Fmt.round,he,ite_eq_left hm]
    simp [show f.low = 0 by rcases hf with rfl | rfl | rfl <;> rfl]
  · rw [hv,num_abs,num_value,mul_assoc,← mul_sub,abs_mul]
    rw [show |if s then (-1:ℝ) else 1| = 1 by cases s <;> simp,one_mul]
    exact unscale _ _ hl lo hr
  · rw [hv,num_value]
    cases s
    · simp only [Bool.false_eq_true,↓reduceIte,one_mul]
      intro
      positivity
    · by_cases hz : n = 0
      · have he' : r = 0 := by
          simp only [hz,Nat.cast_zero,zero_div,zero_mul,sub_zero,abs_of_nonneg (show (0:ℝ) ≤ r by positivity)] at hr
          by_contra! h
          linarith [show (1:ℝ) ≤ r by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)]
        simp [he']
      intro hp
      have ht : 0 < (n:ℝ)/d*2^q := by positivity
      simp only [↓reduceIte,neg_one_mul] at hp
      linarith

theorem f32_nearest (s : Bool) {n d : Nat} {q : ℤ} (hd : 0 < d)
    (hb : |((Ex.num s n d q).toRat : ℝ)| ≤ 2^127) :
    let y := ((Ex.num s n d q).toRat : ℝ)
    ∃ w, f32.round .rn false false (.num s n d q) = some w ∧ (f32.ex false w).fin = true ∧
      |((f32.ex false w).toRat : ℝ) - y| ≤ max (|y| / 2^24) (1/2^150) ∧
      (0 ≤ y → 0 ≤ ((f32.ex false w).toRat : ℝ)) := by
  have h := Fmt.nearest (f := f32) (.inr (.inr rfl)) s hd (n := n) (q := q) (hb.trans (by
    change (2:ℝ)^127 ≤ (2*2^23-1) * 2^(104:ℤ)
    norm_num))
  rw [show (2:ℝ)^(-(f32.exponentBias:ℤ)-f32.fracWidth) = 1/2^150 by
    change (2:ℝ)^(-150:ℤ) = _; norm_num] at h
  exact h

theorem f16_nearest (s : Bool) {n d : Nat} {q : ℤ} (hd : 0 < d)
    (hb : |((Ex.num s n d q).toRat : ℝ)| ≤ 65504) :
    let y := ((Ex.num s n d q).toRat : ℝ)
    ∃ w, f16.round .rn false false (.num s n d q) = some w ∧ (f16.ex false w).fin = true ∧
      |((f16.ex false w).toRat : ℝ) - y| ≤ max (|y| / 2^11) (1/2^25) ∧
      (0 ≤ y → 0 ≤ ((f16.ex false w).toRat : ℝ)) := by
  have h := Fmt.nearest (f := f16) (.inl rfl) s hd (n := n) (q := q) (hb.trans (by
    change (65504:ℝ) ≤ (2*2^10-1) * 2^(5:ℤ)
    norm_num))
  rw [show (2:ℝ)^(-(f16.exponentBias:ℤ)-f16.fracWidth) = 1/2^25 by
    change (2:ℝ)^(-25:ℤ) = _; norm_num] at h
  exact h

theorem bf16_nearest (s : Bool) {n d : Nat} {q : ℤ} (hd : 0 < d)
    (hb : |((Ex.num s n d q).toRat : ℝ)| ≤ 2^127) :
    let y := ((Ex.num s n d q).toRat : ℝ)
    ∃ w, bf16.round .rn false false (.num s n d q) = some w ∧ (bf16.ex false w).fin = true ∧
      |((bf16.ex false w).toRat : ℝ) - y| ≤ max (|y| / 2^8) (1/2^134) ∧
      (0 ≤ y → 0 ≤ ((bf16.ex false w).toRat : ℝ)) := by
  have h := Fmt.nearest (f := bf16) (.inr (.inl rfl)) s hd (n := n) (q := q) (hb.trans (by
    change (2:ℝ)^127 ≤ (2*2^7-1) * 2^(120:ℤ)
    norm_num))
  rw [show (2:ℝ)^(-(bf16.exponentBias:ℤ)-bf16.fracWidth) = 1/2^134 by
    change (2:ℝ)^(-134:ℤ) = _; norm_num] at h
  exact h

#print axioms f32_nearest
#print axioms f16_nearest
#print axioms bf16_nearest

end Lachesis.Float
