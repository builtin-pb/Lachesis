import Proofs.Kit.Value.Round.Step

/-!
# Exponential, reciprocal and logarithm from PTX's approximate-result relation

The step estimates include the rounding before the steps and flushing
after them. For the exponential a flushed input uses the exact table
entry for zero. Reciprocal and logarithm take a positive normal input.
-/

namespace Lachesis.Float

local notation "v[" x "]" => (Ex.toRat (Fmt.ex f32 false x) : ℝ)

variable {x w : Nat}

set_option maxRecDepth 2048

private theorem nonspecial {g : Fn} {e : Err} (h : Holds g true [x] w)
    (hs : g.special [f32.ex true x] = none) (hb : g.bound [f32.ex true x] = some e) :
    ∃ r, f32.flush true r = w ∧ e.Holds f32 (g.real [((f32.ex true x).toRat : ℝ)]) r := by
  simp only [Holds,List.map_cons,List.map_nil,hs] at h
  exact h.2 e hb

private theorem steps {k : Nat} {y : ℝ} (hk : k ≤ 2)
    (h : ∃ r, f32.flush true r = w ∧ (Err.mk k 0 0).Holds f32 y r) (hm : |y| ≤ 2^40) :
    (f32.ex false w).fin = true ∧
    |v[w] - y| ≤ (1 + (k:ℝ)*2.011)/2^24 * |y| + 1/2^125 ∧ (0 ≤ y → 0 ≤ v[w]) := by
  obtain ⟨r,rfl,-,z,c,hz,hc,hd⟩ := h
  have : z = y := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hz))
  subst z
  exact hc.step hm hk hd

theorem Holds.ex2_masked (h : Holds .ex2 true [x] w) (hx : f32.ex false x = .inf true) :
    w = 0 := by
  have he : f32.ex true x = .inf true := by
    unfold Fmt.ex at hx ⊢
    cases hd : f32.decode x
    · rw [hd] at hx; exact hx
    · rw [hd] at hx; contradiction
  simp only [Holds,List.map_cons,List.map_nil,he] at h
  exact h.2

set_option maxRecDepth 4096 in
private theorem ex2_zero {s n d q} (h : Holds .ex2 true [x] w)
    (hx : f32.ex true x = .num s n d q) (hn : n = 0) (ht : |v[x]| ≤ 1/2^126) :
    (f32.ex false w).fin = true ∧ 0 ≤ v[w] ∧
      |v[w] - (2:ℝ)^v[x]| ≤ 6/2^24 * (2:ℝ)^v[x] + 1/2^125 := by
  simp only [Holds,List.map_cons,List.map_nil,hx,hn] at h
  have hw : w = 0x3f800000 := h.2
  rw [hw,show ((f32.ex false 0x3f800000).toRat : ℝ) = 1 by
    norm_num [Ex.toRat,show f32.ex false 0x3f800000 = .num false (2^23) 1 (-23) from rfl]]
  refine ⟨rfl,zero_le_one,?_⟩
  have hl : |Real.log 2| ≤ 1 := by
    rw [abs_of_pos (Real.log_pos (by norm_num))]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₀ : |Real.log 2 * v[x]| ≤ 1/2^126 := by
    rw [abs_mul]
    exact (mul_le_mul hl ht (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  rw [abs_sub_comm,Real.rpow_def_of_pos (by norm_num)]
  linarith [Real.abs_exp_sub_one_le (h₀.trans (by norm_num)),Real.exp_pos (Real.log 2 * v[x])]

/-- Two steps. The absolute term covers both underflow and the FTZ input. -/
theorem Holds.ex2_error (h : Holds .ex2 true [x] w) (hf : (f32.ex false x).fin = true)
    (hx : v[x] ≤ 9) :
    (f32.ex false w).fin = true ∧ 0 ≤ v[w] ∧
      |v[w] - (2:ℝ)^v[x]| ≤ 6/2^24 * (2:ℝ)^v[x] + 1/2^125 := by
  have he := (f32_flush hf).2
  split at he
  · obtain ⟨⟨_,hh⟩,ht⟩ := he
    exact ex2_zero h hh rfl ht.le
  have hs : Fn.special .ex2 [f32.ex true x] = none ∨
      (∃ s d q, f32.ex true x = .num s 0 d q) := by
    rw [he]
    cases h' : f32.ex false x with
    | num s n d q =>
      cases n
      · exact .inr ⟨_,_,_,rfl⟩
      · exact .inl rfl
    | _ => rw [h'] at hf; contradiction
  rcases hs with hs|⟨_,_,_,h₀⟩
  · have hm : |(2:ℝ)^v[x]| ≤ 2^40 := by
      rw [abs_of_pos (by positivity)]
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hx).trans ?_
      norm_num
    have ht := nonspecial (e := ⟨2,0,0⟩) h hs rfl
    rw [he,Fn.real] at ht
    obtain ⟨hw,hw',hp⟩ := steps (k := 2) (by decide) ht hm
    refine ⟨hw,hp (by positivity),?_⟩
    rw [Nat.cast_ofNat,abs_of_pos (by positivity : 0 < (2:ℝ)^v[x])] at hw'
    linarith [show 0 < (2:ℝ)^v[x] by positivity]
  · refine ex2_zero h h₀ rfl ?_
    rw [← he,h₀]
    norm_num [Ex.toRat]

#print axioms Holds.ex2_error
#print axioms Holds.ex2_masked


private theorem normal_pos (hf : (f32.ex false x).fin = true) (hl : 1/2 ≤ v[x]) :
    f32.ex true x = f32.ex false x ∧
    ∃ n d q, f32.ex true x = .num false (n+1) d q := by
  have he := f32_normal hf (by linarith [le_abs_self v[x]])
  refine ⟨he,?_⟩
  rw [he]
  cases hx : f32.ex false x with
  | num s n d q =>
    cases n
    · simp [hx,Ex.toRat] at hl; norm_num at hl
    · cases s
      · exact ⟨_,_,_,rfl⟩
      · have h0 : (f32.ex false x).toRat ≤ 0 := by
          rw [hx, Ex.toRat, ite_eq_left rfl, neg_one_mul, neg_mul, neg_nonpos]
          positivity
        have h0' : v[x] ≤ 0 := by exact_mod_cast h0
        linarith
  | _ => rw [hx] at hf; contradiction

/-- One step. On this input interval the flush and underflow error
can be included in the relative coefficient. -/
theorem Holds.rcp_error (h : Holds .rcp true [x] w) (hf : (f32.ex false x).fin = true)
    (hl : 1/2 ≤ v[x]) (hu : v[x] ≤ 2^29) :
    (f32.ex false w).fin = true ∧ 0 < v[w] ∧
      |v[w] - v[x]⁻¹| ≤ 3.1/2^24 * v[x]⁻¹ := by
  obtain ⟨he,n,d,q,h'⟩ := normal_pos hf hl
  have hs : Fn.special .rcp [f32.ex true x] = none := by rw [h']; rfl
  have ht := nonspecial (e := ⟨1,0,0⟩) h hs rfl
  rw [he,Fn.real] at ht
  have hp : 0 < v[x] := by linarith
  have h₀ := (one_div_le_one_div_of_le hp hu)
  have h₁ := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2) hl
  rw [one_div v[x]] at h₀ h₁
  have hm : |v[x]⁻¹| ≤ 2^40 := by rw [abs_of_pos (by positivity)]; linarith
  obtain ⟨hw,hw',-⟩ := steps (k := 1) (by decide) ht hm
  rw [Nat.cast_one,abs_of_pos (by positivity : 0 < v[x]⁻¹)] at hw'
  exact ⟨hw,by linarith [(abs_le.mp hw').1],by linarith⟩

private theorem lg2_bound (h : Holds .lg2 true [x] w) (hf : (f32.ex false x).fin = true)
    (hl : 1/2 ≤ v[x]) :
    ∃ r, f32.flush true r = w ∧ ∃ z c,
      |z - Real.logb 2 v[x]| ≤ max 1 |Real.logb 2 v[x]| / 2^22 ∧
      Rounds f32 z c ∧ |f32.ord r - f32.ord c| ≤ (0:ℤ) := by
  obtain ⟨he,n,d,q,h'⟩ := normal_pos hf hl
  have hs : Fn.special .lg2 [f32.ex true x] = none := by rw [h']; rfl
  have he' : tp (-22) = 1/2^22 := by
    unfold tp
    rw [Real.rpow_neg (by norm_num)]
    norm_num
  by_cases hq : 1/2 < (f32.ex true x).toRat ∧ (f32.ex true x).toRat < 2
  · have ht := nonspecial (e := ⟨0,1/2^22,0⟩) h hs (by simp only [Fn.bound,hq,↓reduceIte,he',and_self])
    rw [he,Fn.real] at ht
    obtain ⟨r,hr,-,z,c,hz,hc,hd⟩ := ht
    refine ⟨r,hr,z,c,?_,hc,hd⟩
    dsimp only at hz
    rw [zero_mul,add_zero] at hz
    exact hz.trans (by gcongr; exact le_max_left _ _)
  · have ht := nonspecial (e := ⟨0,0,1/2^22⟩) h hs (by simp only [Fn.bound,hq,↓reduceIte,he'])
    rw [he,Fn.real] at ht
    obtain ⟨r,hr,-,z,c,hz,hc,hd⟩ := ht
    refine ⟨r,hr,z,c,?_,hc,hd⟩
    dsimp only at hz
    linarith [le_max_right (1:ℝ) |Real.logb 2 v[x]|]

theorem logb_two_abs {a : ℝ} (hl : 1/2 ≤ a) (hu : a ≤ 2^29) : |Real.logb 2 a| ≤ 29 := by
  have ha : 0 < a := by linarith
  rw [abs_le, Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) ha,
    Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) ha, Real.rpow_neg (by norm_num)]
  norm_num
  constructor <;> linarith

/-- Both the relative and the absolute specifications of lg2, followed
by rounding and flushing. -/
theorem Holds.lg2_error (h : Holds .lg2 true [x] w) (hf : (f32.ex false x).fin = true)
    (hl : 1/2 ≤ v[x]) (hu : v[x] ≤ 2^29) :
    (f32.ex false w).fin = true ∧ |v[w] - Real.logb 2 v[x]| ≤
      29 * (5/2^24 + 4/2^48) + 1/2^125 := by
  obtain ⟨r,rfl,z,c,hz,hc,hd⟩ := lg2_bound h hf hl
  have hm := logb_two_abs hl hu
  have hz' := hz.trans (div_le_div_of_nonneg_right
    (max_le (by norm_num : (1:ℝ) ≤ 29) hm) (by positivity))
  have hm' : |z| ≤ 29 + 29 / 2^22 := by
    linarith [abs_sub_abs_le_abs_sub z (Real.logb 2 v[x])]
  obtain ⟨hw,hw',-⟩ := hc.step (by linarith) (k := 0) (by decide) hd
  rw [Nat.cast_zero,zero_mul,add_zero] at hw'
  exact ⟨hw,(abs_sub_le _ z _).trans (by linarith)⟩

#print axioms Holds.rcp_error
#print axioms Holds.lg2_error

end Lachesis.Float
