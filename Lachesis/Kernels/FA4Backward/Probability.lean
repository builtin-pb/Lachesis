import Kernels.FA4Backward.Stable
import Kernels.FA4Causal.CloseChain

/-! # The softmax factor evaluated from the saved natural logarithm

An active key itself supplies a positive lower bound on the denominator.
No estimate on an empty row is needed. Keep all estimates in base two from
the preprocessing multiplication through the approximate exponential. -/

namespace Lachesis.Backward
open FA4Causal (value charge G)
open Lachesis.Float (f32 bf16)
open Finset (range)
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace Probability

local notation "v[" x "]" => value f32 x

theorem scale_pos : 0 < scale₂ :=
  (Float.f32_pos (x := 0x3e0293ee) (by decide +kernel)).2

theorem abs_sum_le_size (x y : Nat → ℝ) :
    |∑ e ∈ range 128, x e * y e| ≤ size x y := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_max_of_le_right (Finset.sum_le_sum fun i _ => ?_))
  rw [abs_mul]
  have ch (a : ℝ) : |a| ≤ charge a := by
    unfold charge
    split
    · next h => simp [h]
    · exact le_max_left ..
  exact mul_le_mul (ch _) (ch _) (abs_nonneg _) ((abs_nonneg _).trans (ch _))

variable {c : Call} {a : Front.KLaunch} {b h i j : Nat}

/-- The true probability is a power of two with a nonpositive exponent,
and the base-two logarithm of the row denominator is bounded. -/
theorem exponent (hc : c.Sizes) (hk : keep c i j)
    (hh : ∀ k < c.keys, keep c i k →
      scale₂ * size (number c a .q b h i) (number c a .k b (h/8) k) ≤ 1024) :
    let x := scale₂ * ∑ e ∈ range 128, number c a .q b h i e * number c a .k b (h/8) j e
    |logZ c a b h i| ≤ 1048 ∧ x ≤ logZ c a b h i ∧
      probability c a b h i j = 2 ^ (x - logZ c a b h i) := by
  let t (k : Nat) := scale₂ * ∑ e ∈ range 128, number c a .q b h i e * number c a .k b (h/8) k e
  let z := normalizer c a b h i
  have hj : j < c.keys := (of_decide_eq_true (show decide (j < c.keys ∧ j + c.queries ≤ i + c.keys) = true from hk)).1
  have mag (k) (kn : k < c.keys) (g : keep c i k) : |t k| ≤ 1024 := by
    unfold t
    rw [abs_mul, abs_of_pos scale_pos]
    exact (mul_le_mul_of_nonneg_left (abs_sum_le_size ..) scale_pos.le).trans (hh k kn g)
  have nonneg (k) : 0 ≤ weight c a b h i k := by
    unfold weight
    split <;> positivity
  have floor : 2 ^ t j ≤ z := by
    have ha := Finset.single_le_sum (f := weight c a b h i) (fun k _ => nonneg k)
      (Finset.mem_range.mpr hj)
    rwa [weight,ite_eq_left hk] at ha
  have pos : 0 < z := lt_of_lt_of_le (by positivity) floor
  have key : c.keys ≤ 2^24 := by
    have h := hc.words.2
    simp [Call.padded, Call.pairs] at h
    omega
  have top : z ≤ (2:ℝ) ^ (1048:ℝ) := by
    calc
      z ≤ ∑ _ ∈ range c.keys, (2:ℝ)^(1024:ℝ) := by
        apply Finset.sum_le_sum
        intro k kn
        unfold weight
        split
        · next g =>
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (abs_le.mp (mag k (Finset.mem_range.mp kn) g)).2
        · positivity
      _ = c.keys * (2:ℝ)^(1024:ℝ) := by simp
      _ ≤ (2:ℝ)^(24:ℝ) * (2:ℝ)^(1024:ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        norm_num
        norm_num at key
        exact_mod_cast key
      _ = _ := by rw [← Real.rpow_add (by norm_num)]; norm_num
  have lo : t j ≤ Real.logb 2 z := (Real.le_logb_iff_rpow_le (by norm_num) pos).mpr floor
  have hi := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) pos).mpr top
  have lower := (abs_le.mp (mag j hj hk)).1
  refine ⟨abs_le.mpr ⟨show -1048 ≤ Real.logb 2 z by linarith only [lower,lo],hi⟩,lo,?_⟩
  change weight c a b h i j / z = (2:ℝ) ^ (t j - Real.logb 2 z)
  rw [Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) pos, weight, ite_eq_left hk]

/-- The approximation and the input perturbation, retaining the factor p
even far below the normal range. -/
theorem exp_error {arg w : Nat} {x d p : ℝ} (he : Float.Holds .ex2 true [arg] w)
    (hf : (f32.ex false arg).fin) (err : |v[arg] - x| ≤ d) (hd : d ≤ 1)
    (hx : x ≤ 0) (hp : p = 2 ^ x) :
    (f32.ex false w).fin ∧ |v[w]| ≤ 21/10 ∧
      |v[w] - p| ≤ p*((1+6*u)*2^d - 1) + 2*f := by
  have low := (abs_le.mp err).1
  have hi := (abs_le.mp err).2
  have hb : v[arg] ≤ 1 := by linarith
  obtain ⟨fw,nw,ew⟩ := Float.Holds.ex2_error he hf (hb.trans (by norm_num))
  change 0 ≤ v[w] at nw
  change |v[w] - (2:ℝ)^v[arg]| ≤ 6 / 2^24 * (2:ℝ)^v[arg] + 1 / 2^125 at ew
  have h1 : (2:ℝ)^v[arg] ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb
  refine ⟨fw,by rw [abs_of_nonneg nw]; linarith only [h1,(abs_le.mp ew).2],?_⟩
  have upper : (2:ℝ)^v[arg] ≤ p * 2^d := by
    rw [hp, ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have lower : p ≤ (2:ℝ)^v[arg] * 2^d := by
    rw [hp, ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have mov : |(2:ℝ)^v[arg] - p| ≤ p * 2^d - p := by
    have nonneg : 0 ≤ p := by rw [hp]; positivity
    have one : (1:ℝ) ≤ 2^d := Real.one_le_rpow (by norm_num) ((abs_nonneg _).trans err)
    refine abs_le.mpr ⟨?_,by linarith only [upper]⟩
    rcases le_total ((2:ℝ)^v[arg]) p with le|le
    · linarith only [lower, mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr one)]
    · linarith only [le,mul_nonneg nonneg (sub_nonneg.mpr one)]
  unfold u f
  linarith only [abs_sub_le v[w] ((2:ℝ)^v[arg]) p, ew, mov, upper]

/-- Negation is exact on normal and subnormal words and on signed zeros. -/
theorem neg_exact {x y : Nat} (h : G .neg [x] y) (hx : (f32.ex false x).fin) :
    (f32.ex false y).fin ∧ v[y] = -v[x] := by
  have lim := Float.f32_magnitude hx
  obtain ⟨s,_,_,xs⟩ := Float.f32_raw rfl lim
  let z := f32.sign (!s) + x % 2^31
  have hz : z < 2^32 := by
    change (if !s then 2^31 else 0) + _ < _
    split <;> omega
  have zm : z % 2^31 = x % 2^31 := by
    change ((if !s then 2^31 else 0) + _) % _ = _
    split <;> omega
  obtain ⟨t,ht,_,zs⟩ := Float.f32_raw zm lim
  rw [Nat.mod_eq_of_lt hz] at ht
  have et : t = !s := by
    have eq : f32.sign (!s) = f32.sign t := Nat.add_right_cancel ht
    cases s <;> cases t <;> first | rfl | contradiction
  subst t
  have fin : (f32.ex false z).fin := by rw [zs]; rfl
  have neg : Float.Arith.eval .rn .neg ([x].map (f32.ex false)) = f32.ex false z := by
    rw [List.map_cons,List.map_nil,xs,zs]
    rfl
  have ey := Float.f32_scalar h (neg.symm ▸ Float.f32_round_ex .rn hz fin)
  rw [ey]
  refine ⟨fin,?_⟩
  unfold value
  rw [xs, zs, Float.num_value, Float.num_value]
  cases s <;> simp

theorem log_scale : (f32.ex false 0x3fb8aa3b).fin ∧ 0 ≤ v[0x3fb8aa3b] ∧ v[0x3fb8aa3b] ≤ 2 := by
  refine ⟨by decide +kernel,?_⟩
  unfold value
  rw [show f32.ex false 0x3fb8aa3b = .num false 12102203 1 (-23) from rfl, Float.num_value]
  norm_num

/-- Converting the saved natural logarithm uses one rounded multiply. -/
theorem log_error {T : Table} (prep : Prepared c a T b h i)
    (fin : (f32.ex false (savedLog c a b h i)).fin) (lim : |v[savedLog c a b h i]| ≤ 2^126) :
    (f32.ex false (T.log₂ b h i)).fin ∧
      |v[T.log₂ b h i] - logZ c a b h i| ≤ logError c a b h i := by
  have hn : savedLog c a b h i ≠ FA4Causal.negInf := by
    intro e; rw [e] at fin; contradiction
  have hg := prep.1
  rw [ite_eq_right hn] at hg
  obtain ⟨hf,hm,hb⟩ := log_scale
  have le : |v[savedLog c a b h i] * v[0x3fb8aa3b]| ≤ 2^127 := by
    rw [abs_mul,abs_of_nonneg hm]
    exact (mul_le_mul lim hb hm (by positivity)).trans (by norm_num)
  obtain ⟨hw,he⟩ := Stable.mul_error hg fin hf le
  rw [abs_mul,abs_of_nonneg hm] at he
  let z := Real.log (normalizer c a b h i)
  let m := v[0x3fb8aa3b]
  let l := v[savedLog c a b h i]
  have diff : l*m - z/Real.log 2 = m*(l-z) + (m-1/Real.log 2)*z := by ring
  have herr := abs_add_le (m*(l-z)) ((m-1/Real.log 2)*z)
  rw [← diff,abs_mul,abs_mul,abs_of_nonneg hm] at herr
  refine ⟨hw,?_⟩
  dsimp only [logZ,logError,u]
  dsimp only [l,m,z] at herr
  have tri := abs_sub_le v[T.log₂ b h i] (l*m) (z/Real.log 2)
  dsimp only [l,m,z] at tri
  linarith only [he,herr,tri]

theorem argument {score log neg arg : Nat} {x z S E : ℝ}
    (hs : (f32.ex false score).fin) (hl : (f32.ex false log).fin)
    (hn : G .neg [log] neg) (ha : G .fma [score,0x3e0293ee,neg] arg)
    (hs₁ : |v[score] * scale₂| ≤ S) (hs₂ : |v[score] * scale₂ - x| ≤ 80*u*S)
    (hl₁ : |v[log] - z| ≤ E) (hl₂ : |z| ≤ 1048) (hS : S ≤ 1024) (hE : E ≤ 1/4) :
    let d := E + 86*u*max 1 S + u*|z|
    (f32.ex false arg).fin ∧ |v[arg] - (x - z)| ≤ d ∧ d ≤ 1 := by
  have hL : |v[log]| ≤ |z| + E := by linarith only [abs_sub_abs_le_abs_sub v[log] z, hl₁]
  obtain ⟨fnn,negv⟩ := neg_exact hn hl
  have mag : |v[score]*scale₂ - v[log]| ≤ S + (|z| + E) :=
    (abs_sub ..).trans (add_le_add hs₁ hL)
  have hb : |v[score]*scale₂ + v[neg]| ≤ 2^120 := by
    rw [negv,← sub_eq_add_neg]
    linarith only [mag,hS,hE,hl₂]
  obtain ⟨fin,err⟩ := Float.f32_fma ha hs (by decide +kernel) fnn hb
  change |v[arg] - (v[score] * scale₂ + v[neg])| ≤
    max (|v[score] * scale₂ + v[neg]| / 2^24) (1/2^150) at err
  rw [negv, ← sub_eq_add_neg] at err
  have er : |v[arg] - (v[score] * scale₂ - v[log])| ≤ u*(6*max 1 S + |z|) := by
    apply err.trans
    unfold u
    apply max_le
    · linarith only [mag,hE,le_max_left (1:ℝ) S,le_max_right (1:ℝ) S]
    · linarith only [le_max_left (1:ℝ) S,abs_nonneg z]
  have mid : |v[score]*scale₂ - v[log] - (x-z)| ≤ 80*u*S + E := by
    rw [sub_sub_sub_comm]
    exact (abs_sub ..).trans (add_le_add hs₂ hl₁)
  refine ⟨fin,?_,?_⟩
  · apply (abs_sub_le _ (v[score]*scale₂ - v[log]) _).trans
    unfold u at *
    linarith only [er,mid,le_max_right (1:ℝ) S]
  · have mm : max 1 S ≤ 1024 := max_le (by norm_num) hS
    unfold u
    linarith only [hE,hl₂,mm]

end Probability
end
end Lachesis.Backward
