import Proofs.Kit.Value.Round.Arithmetic
import Proofs.Kit.Value.Round.Step
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Weight errors in the narrow merge

The kernel uses f32 subtraction and `ex2.approx.f32` with
gradual underflow. The bound uses PTX's two-step allowance on the
exponential of the rounded difference.
-/

namespace Lachesis.SealKV

open Lachesis.Float

local notation "v[" x "]" => (Ex.toRat (Fmt.ex f32 false x) : ℝ)

private theorem ex2_zero {x w : Nat} {s : Bool} {d : Nat} {q : ℤ}
    (h : Holds .ex2 false [x] w) (hx : f32.ex false x = .num s 0 d q) : w = 0x3f800000 := by
  have he := h.2
  simp only [List.map_cons, List.map_nil, hx, Fn.special] at he
  exact he

/-- The grid below magnitude 32 has half-ulp at most 2⁻²⁰. -/
private theorem nearest_below32 (s : Bool) {n : Nat} {q : ℤ}
    (h : |((Ex.num s n 1 q).toRat : ℝ)| < 32) :
    ∃ w, f32.round .rn false false (.num s n 1 q) = some w ∧
      (f32.ex false w).fin = true ∧ |v[w] - ((Ex.num s n 1 q).toRat : ℝ)| ≤ 16 / 2^24 := by
  let a := (n : ℝ) / ((1 : ℕ) : ℝ) * 2^q
  have ha : a < (2 : ℝ)^(5 : ℤ) := by
    rw [num_abs] at h
    rw [show (2 : ℝ)^(5 : ℤ) = 32 by norm_num]
    exact h
  obtain ⟨L, hl, hi, lo, k, hk, hplace⟩ := f32.grid_rn s n (by decide : 0 < 1) q
  have hL : L ≤ 4 := by
    by_contra! hL
    have hmin : (2 : ℝ)^(5 : ℤ) ≤ 2^L := zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (hmin.trans (lo (by change -126 < L; omega))).not_gt ha
  have hcap : a ≤ (2*2^f32.fracWidth-1) * 2^((f32.exponentBias:ℤ)-f32.fracWidth) := by
    refine ha.le.trans ?_
    change (2 : ℝ)^(5 : ℤ) ≤ (2*2^23-1) * 2^(104 : ℤ)
    norm_num
  obtain ⟨hu, hn, hb⟩ := Fmt.rn_fits (.inr (.inr rfl)) hcap hl hi lo hk
  obtain ⟨hf, hv⟩ := Fmt.ex_place (.inr (.inr rfl)) s hl hu hn hb
  refine ⟨_, by rw [Fmt.round, hplace, ite_eq_left hb] <;> simp [show f32.low = 0 from rfl], hf, ?_⟩
  change |(k : ℝ) - a*2^((23 : ℤ)-L)| ≤ 1/2 at hk
  have he := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (2 : ℝ)^(L-23))
  rw [← abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^(L-23)), ← abs_mul, sub_mul, mul_assoc,
    ← zpow_add₀ two_ne_zero, show (23 : ℤ)-L+(L-23) = 0 by ring, zpow_zero, mul_one] at he
  have hp : (2 : ℝ)^(L-23) ≤ 2^(-19 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [hv, num_value, show f32.fracWidth = 23 from rfl,
    mul_assoc, ← mul_sub, abs_mul, show |if s then (-1 : ℝ) else 1| = 1 by cases s <;> norm_num, one_mul]
  rw [abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^(L-23))] at he
  calc
    _ ≤ 1/2 * 2^(L-23) := he
    _ ≤ 1/2 * 2^(-19 : ℤ) := mul_le_mul_of_nonneg_left hp (by norm_num)
    _ = _ := by norm_num

private theorem sub_value {x m : Nat} (hx : (f32.ex false x).fin = true)
    (hm : (f32.ex false m).fin = true) :
    ∃ s n q, Arith.sub.eval .rn ([x,m].map (f32.ex false)) = .num s n 1 q ∧
      v[x] - v[m] = ((Ex.num s n 1 q).toRat : ℝ) := by
  have dyadic {w : Nat} (h : (f32.ex false w).fin = true) : ∃ s n q, f32.ex false w = .num s n 1 q := by
    obtain ⟨t, ht⟩ := Fmt.decode_fin h
    rw [Fmt.ex, ht]
    exact ⟨_, _, _, rfl⟩
  obtain ⟨sx, nx, qx, ex⟩ := dyadic hx
  obtain ⟨sm, nm, qm, em⟩ := dyadic hm
  let e := min qx qm
  let k := Ex.over sx nx 1 (qx - e) + Ex.over (!sm) nm 1 (qm - e)
  let s := if k = 0 then (if sx == !sm then sx else Mode.rn == .rm) else decide (k < 0)
  refine ⟨s, k.natAbs, e, by simp [s, k, e, ex, em, Arith.eval, Ex.withSign, Ex.isNeg, Ex.add], ?_⟩
  rw [ex, em, sub_eq_add_neg, ← show ((Ex.num (!sm) nm 1 qm).toRat : ℝ) =
      -((Ex.num sm nm 1 qm).toRat : ℝ) by cases sm <;> simp [num_value]]
  rw [over_rat sx nx (min_le_left qx qm), over_rat (!sm) nm (min_le_right qx qm), ← add_mul, ← Int.cast_add]
  have hsign : (if s then (-1 : ℝ) else 1) * (k.natAbs : ℝ) = (k : ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rcases lt_trichotomy k 0 with hn | hz | hp
    · have hn' : (k : ℝ) < 0 := by exact_mod_cast hn
      simp [s, hn, hn.ne, abs_of_neg hn']
    · simp [hz]
    · have hp' : (0 : ℝ) ≤ k := by exact_mod_cast hp.le
      simp [s, hp.ne', hp.not_gt, abs_of_nonneg hp']
  rw [num_value, Nat.cast_one, div_one, ← mul_assoc, hsign]

private theorem centered_sub {x m z : Nat}
    (hx : (f32.ex false x).fin = true) (hm : (f32.ex false m).fin = true)
    (hsub : (AluOp.flt .sub f32 1 .rn false false).gives [x,m] z)
    (hl : -(32 : ℝ) ≤ v[x] - v[m]) (hu : v[x] - v[m] ≤ 0) :
    (f32.ex false z).fin = true ∧ |v[z] - (v[x] - v[m])| ≤ 16 / 2^24 := by
  have habs : |v[x] - v[m]| ≤ 32 := abs_le.mpr ⟨hl, hu.trans (by norm_num)⟩
  rcases habs.eq_or_lt with heq | hlt
  · have hv : v[x] - v[m] = (-32 : ℤ) := by
      rw [abs_of_nonpos hu] at heq
      norm_num
      linarith
    obtain ⟨hf, hz⟩ := f32_sub_int_exact hsub hx hm (n := -32) hv (by decide)
    norm_num at hv hz
    exact ⟨hf, by rw [hz, hv]; norm_num⟩
  · obtain ⟨s, n, q, he, hv⟩ := sub_value hx hm
    rw [hv] at hlt ⊢
    obtain ⟨w, hw, hfin, herr⟩ := nearest_below32 s hlt
    rw [f32_scalar hsub (he.symm ▸ hw)]
    exact ⟨hfin, herr⟩

/-- Equal finite LSEs subtract to zero, so the PTX exponentiation returns exactly one. -/
theorem centered_weight_exact {x m z w : Nat}
    (hx : (f32.ex false x).fin = true) (hm : (f32.ex false m).fin = true)
    (hsub : (AluOp.flt .sub f32 1 .rn false false).gives [x,m] z)
    (hex : Holds .ex2 false [z] w) (hcenter : v[x] = v[m]) :
    w = 0x3f800000 := by
  have hzero : v[x] - v[m] = (0 : ℤ) := by simp [hcenter]
  obtain ⟨hf, hv⟩ := f32_sub_int_exact hsub hx hm hzero (by decide)
  obtain ⟨r, hr⟩ := Fmt.decode_fin hf
  have he : f32.ex false z = .num (f32.model z).signBit r.sig.natAbs 1 (r.exp-r.frac) := by
    rw [Fmt.ex, hr]
    rfl
  have ha : |v[z]| = 0 := by rw [hv]; norm_num
  rw [he, num_abs] at ha
  have hn : r.sig.natAbs = 0 := by
    simpa [zpow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)] using ha
  rw [hn] at he
  exact ex2_zero hex he

set_option maxRecDepth 4096 in
private theorem exp2_error {x w : Nat} (h : Holds .ex2 false [x] w)
    (hf : (f32.ex false x).fin = true) (hl : -(33:ℝ) ≤ v[x]) (hu : v[x] ≤ 1) :
    (f32.ex false w).fin = true ∧ |v[w] - (2:ℝ)^v[x]| ≤ (21/4)/2^24 * (2:ℝ)^v[x] := by
  let y := (2:ℝ)^v[x]
  have hmin : 1/(2:ℝ)^33 ≤ y := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hl
  have hmax : y ≤ 2 := by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu
  have hz : 0 < y := by dsimp [y]; positivity
  have hspecial : Fn.special .ex2 [f32.ex false x] = none ∨
      ∃ s d q, f32.ex false x = .num s 0 d q := by
    cases hx : f32.ex false x with
    | num s n d q =>
      cases n
      · exact .inr ⟨_,_,_,rfl⟩
      · exact .inl rfl
    | _ => rw [hx] at hf; contradiction
  rcases hspecial with hs | ⟨s,d,q,hs⟩
  · have h' := h.2
    simp only [List.map_cons,List.map_nil,hs] at h'
    obtain ⟨r,hr,he⟩ := h' ⟨2,0,0⟩ rfl
    have hwr : r = w := hr
    subst r
    obtain ⟨_,z,c,hz',hc,hd⟩ := he
    simp only [Fn.real,zero_mul,add_zero] at hz'
    change |z-y| ≤ 0 at hz'
    obtain rfl : z = y := sub_eq_zero.mp (abs_nonpos_iff.mp hz')
    have hy : |y| ≤ 2^40 := by rw [abs_of_pos hz]; linarith
    obtain ⟨hcf,hce,_⟩ := hc.nearest hy
    have hcA : |v[c]| ≤ y + (y/2^24 + 1/2^150) := by
      rw [abs_of_pos hz] at hce
      linarith [(abs_sub_abs_le_abs_sub v[c] y).trans hce,abs_of_pos hz]
    obtain ⟨hw,he',_⟩ := f32_step_error hcf (by linarith) (by decide : 2 ≤ 2) hd
    refine ⟨hw,(abs_sub_le _ v[c] _).trans ?_⟩
    rw [abs_of_pos hz] at hce
    have ht := mul_le_mul_of_nonneg_left hcA (by norm_num : 0 ≤ (2:ℝ)*(2.01/2^24))
    push_cast at he'
    linarith only [hmin,hce,he',ht]
  · rw [ex2_zero h hs]
    have hx : v[x] = 0 := by rw [hs]; simp [Ex.toRat]
    rw [hx,Real.rpow_zero]
    have hone : f32.ex false 0x3f800000 = .num false (2^23) 1 (-23) := rfl
    rw [hone]
    norm_num [Ex.toRat,Ex.fin]

private theorem exp_perturbation {x z : ℝ} (h : |z-x| ≤ 16/2^24) :
    |(2 : ℝ)^z - (2 : ℝ)^x| ≤ (23/2)/2^24 * (2 : ℝ)^x := by
  let t := Real.log 2 * (z-x)
  have hlog : |Real.log 2| ≤ 7/10 := by
    rw [abs_of_pos (Real.log_pos (by norm_num))]
    exact Real.log_two_lt_d9.le.trans (by norm_num)
  have ht : |t| ≤ (56/5)/2^24 := by
    rw [abs_mul]
    exact (mul_le_mul hlog h (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 7/10)).trans_eq (by ring)
  have he := Real.abs_exp_sub_one_sub_id_le (ht.trans (by norm_num))
  have hsq : t^2 ≤ ((56/5)/2^24)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have htri := abs_sub_le (Real.exp t - 1) t 0
  simp only [sub_zero] at htri
  have hrel : |Real.exp t - 1| ≤ (23/2)/2^24 :=
    htri.trans (by linarith only [he, hsq, ht])
  have hbase : (0 : ℝ) < 2 := by norm_num
  rw [show z = (z-x) + x by ring, Real.rpow_add hbase, ← sub_one_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hbase _), Real.rpow_def_of_pos hbase]
  exact mul_le_mul_of_nonneg_right hrel (by positivity)

/-- An f32 subtract and non-FTZ PTX `ex2.approx.f32` give this relative
weight error on a centered finite log-sum-exp. -/
theorem weight_error {x m z w : Nat}
    (hx : (f32.ex false x).fin = true) (hm : (f32.ex false m).fin = true)
    (hsub : (AluOp.flt .sub f32 1 .rn false false).gives [x,m] z)
    (hex : Holds .ex2 false [z] w)
    (hl : -(32:ℝ) ≤ v[x]-v[m]) (hu : v[x]-v[m] ≤ 0) :
    (f32.ex false w).fin = true ∧
      |v[w] - (2:ℝ)^(v[x]-v[m])| ≤ 17/2^24 * (2:ℝ)^(v[x]-v[m]) := by
  let x' := v[x]-v[m]
  obtain ⟨hz, hs⟩ := centered_sub hx hm hsub hl hu
  obtain ⟨hw, he⟩ := exp2_error hex hz (by linarith [(abs_le.mp hs).1]) (by linarith [(abs_le.mp hs).2])
  have hweight := exp_perturbation hs
  have hpos : 0 ≤ (2 : ℝ)^x' := by positivity
  have hup : (2 : ℝ)^v[z] ≤ (1+(23/2)/2^24)*(2 : ℝ)^x' := by
    linarith [(abs_le.mp hweight).2]
  have hmul := mul_le_mul_of_nonneg_left hup (by norm_num : (0 : ℝ) ≤ (21/4)/2^24)
  refine ⟨hw, (abs_sub_le _ ((2 : ℝ)^v[z]) _).trans ?_⟩
  linarith only [he, hweight, hmul, hpos]

/-- The first unmasked piece rescales the empty history by zero. -/
theorem first_rescale {m z a : Nat} (hm : (f32.ex false m).fin = true)
    (hsub : (AluOp.flt .sub f32 1 .rn false false).gives [0xff800000,m] z)
    (hex : Holds .ex2 false [z] a) : a = 0 := by
  obtain ⟨t,ht⟩ := Fmt.decode_fin hm
  have hneg : f32.ex false 0xff800000 = .inf true := rfl
  have hz : z = 0xff800000 := by
    apply f32_scalar hsub
    simp only [List.map_cons,List.map_nil,Arith.eval,hneg]
    rw [Fmt.ex,ht]
    rfl
  subst z
  exact hex.2

#print axioms ex2_zero
#print axioms nearest_below32
#print axioms sub_value
#print axioms centered_sub
#print axioms centered_weight_exact
#print axioms exp_perturbation
#print axioms weight_error

end Lachesis.SealKV
