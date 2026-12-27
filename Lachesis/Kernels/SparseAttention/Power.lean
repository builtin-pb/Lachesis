import Kernels.SparseAttention.Expo
import Kernels.SparseAttention.Peak
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A live power and a move of its centre

The reference mass is shifted by the actual finite centre. A move
compares against the ratio of two such shifts. Its size can be arbitrarily
small when another lane asks the warp to move. Each occurrence of ex2
has its own error, which may cross zero on underflow.
-/

namespace Lachesis.SparseAttention
open Lachesis.Float (f32)
open _root_.Real (exp log)
local notation "v[" x "]" => value f32 x

private theorem log_bounds : 0.69 ≤ log 2 ∧ log 2 ≤ 0.70 := by
  have h := abs_le.mp Real.log_two_near_10
  constructor <;> linarith only [h.1, h.2]

private theorem log_pos : 0 < log 2 := Real.log_pos (by norm_num)

private theorem rounded {x T : ℝ} {a : Nat} (hT : 0 ≤ T)
    (hx : |x| ≤ 2.002*T + 0.0002)
    (hr : |v[a] - x| ≤ max (|x| / 2^24) (1/2^150)) :
    |v[a] - x| ≤ 0.00000012*T + 0.000000001 :=
  hr.trans (max_le (by linarith only [hx, hT]) (by linarith only [hT]))

private theorem exp_lower {x y ε : ℝ} (h : |x-y| ≤ ε) :
    (1-ε) * exp x ≤ exp y := by
  have h₀ : 1-ε ≤ exp (y-x) := by
    linarith only [(abs_le.mp h).2, Real.add_one_le_exp (y-x)]
  have h₁ := mul_le_mul_of_nonneg_right h₀ (Real.exp_pos x).le
  rwa [← Real.exp_add, sub_add_cancel] at h₁

/-- For a small perturbation of the exponent apply the tangent bound
in both directions, then charge the two steps of ex2. -/
private theorem power_gap {a p : Nat} {y ε : ℝ}
    (ha : (f32.ex false a).fin = true) (hm : v[a] ≤ 8)
    (hp : Float.Holds .ex2 false [a] p)
    (he : |v[a]*log 2 - y| ≤ ε) (hu : ε ≤ 0.0095) :
    (f32.ex false p).fin = true ∧
      |v[p] - exp y| ≤ (1.02*ε + 0.0000005) * exp y + 1/2^145 := by
  obtain ⟨hf, hr⟩ := ex2_error hp ha hm
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (log 2) v[a]] at hr
  let x := v[a]*log 2
  have hz := (abs_nonneg _).trans he
  have hy := (Real.exp_pos y).le
  have hl : (1-ε) * exp x ≤ exp y := exp_lower he
  have hl' : (1-ε) * exp y ≤ exp x := exp_lower ((abs_sub_comm _ _).trans_le he)
  have hb : exp x ≤ 1.01 * exp y := by
    linarith only [hy, hl, mul_le_mul_of_nonneg_right hu (Real.exp_pos x).le]
  have hδ : |exp x - exp y| ≤ 1.01*ε*exp y := by
    rw [abs_le]
    constructor <;> linarith only [hl, hl', mul_le_mul_of_nonneg_left hb hz, mul_nonneg hz hy]
  refine ⟨hf, (abs_sub_le _ (exp x) _).trans ?_⟩
  linarith only [hr, hb, hδ, hy, mul_nonneg hz hy]

private theorem mass_le {y : ℝ} (h : y ≤ 7*log 2 - 0.32) : exp y ≤ 97 := by
  have h₇ : exp (7 * log 2) = 128 := by
    rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have h₀ : 1.32 ≤ exp (7*log 2 - y) := by
    linarith only [h, Real.add_one_le_exp (7*log 2 - y)]
  have h₁ := mul_le_mul_of_nonneg_right h₀ (Real.exp_pos y).le
  rw [← Real.exp_add, sub_add_cancel, h₇] at h₁
  linarith only [h₁]

/-- Compare one exponentiated score to the exact dot D at natural scale α.
The FMA uses the stored base-two scale S and the negation of the centre. -/
theorem initial_power {x c z a p S : Nat} {T D α : ℝ} (hT : 0 ≤ T) (hu : T ≤ 1024)
    (hx : (f32.ex false x).fin = true) (hc : (f32.ex false c).fin = true)
    (hw : c < 2^32) (hs : (f32.ex false S).pos = true) (hD : |v[S]*D| ≤ T)
    (hα : |α - log 2*v[S]| ≤ v[S]/2^20)
    (he : |v[S]*v[x] - v[S]*D| ≤ 181/2^24*T + 1/2^124)
    (hc' : |v[c]| ≤ 1.001*T + 0.0001) (hm : v[x]*v[S] - v[c] ≤ 6.5)
    (hz : G .neg [c] z) (ha : G .fma [x,S,z] a) (hp : Float.Holds .ex2 false [a] p) :
    let Z := exp (α*D - v[c]*log 2)
    (f32.ex false p).fin = true ∧ |v[p]| ≤ 100 ∧ Z ≤ 100 ∧
      |v[p]-Z| ≤ (0.000010*T + 0.0000015)*Z + 1/2^145 := by
  intro Z
  obtain ⟨fs, ps⟩ := Float.f32_pos hs
  change 0 < v[S] at ps
  obtain ⟨fz, ez⟩ := hz.negate hw hc
  rw [mul_comm v[S] v[x]] at he
  have hb : |v[x]*v[S] - v[c]| ≤ 2.002*T + 0.0002 := by
    refine (abs_sub _ _).trans ?_
    linarith only [he, hT, hD, hc', abs_sub_abs_le_abs_sub (v[x]*v[S]) (v[S]*D)]
  have hb' : |v[x]*v[S] + v[z]| ≤ 2^120 := by
    rw [ez, ← sub_eq_add_neg]
    linarith only [hb, hu]
  obtain ⟨fa, ra⟩ := Float.f32_fma ha hx fs fz hb'
  change |v[a] - (v[x]*v[S] + v[z])| ≤ max (|v[x]*v[S] + v[z]|/2^24) (1/2^150) at ra
  rw [ez, ← sub_eq_add_neg] at ra
  have hr := rounded hT hb ra
  have harg : v[a] ≤ 6.501 := by linarith only [(abs_le.mp hr).2, hu, hm]
  have hd : |v[a] - (v[S]*D - v[c])| ≤ 0.000011*T + 0.000000002 := by
    refine (abs_sub_le _ (v[x]*v[S] - v[c]) _).trans ?_
    rw [show v[x]*v[S] - v[c] - (v[S]*D - v[c]) = v[x]*v[S] - v[S]*D by ring]
    linarith only [he, hr, hT]
  have hen : |v[a]*log 2 - (α*D - v[c]*log 2)| ≤ 0.000009*T + 0.00000001 := by
    rw [show v[a]*log 2 - (α*D - v[c]*log 2) =
      (v[a] - (v[S]*D - v[c]))*log 2 + (log 2*v[S]-α)*D by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul (log 2*v[S]-α), abs_of_pos log_pos, abs_sub_comm (log 2*v[S]) α]
    rw [abs_mul, abs_of_pos ps] at hD
    linarith only [mul_le_mul hd log_bounds.2 log_pos.le (by positivity),
      mul_le_mul_of_nonneg_right hα (abs_nonneg D), hD, hT]
  have hZ : Z ≤ 97 := by
    apply mass_le
    linarith only [(abs_le.mp hen).1, mul_le_mul_of_nonneg_right harg log_pos.le, hu, log_bounds.1]
  have hZ' : 0 ≤ Z := (Real.exp_pos _).le
  obtain ⟨fp, ep⟩ := power_gap fa (by linarith only [harg]) hp hen (by linarith only [hu])
  have err : |v[p]-Z| ≤ (0.000010*T + 0.0000015)*Z + 1/2^145 :=
    ep.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hT]) hZ') le_rfl)
  refine ⟨fp, ?_, hZ.trans (by norm_num), err⟩
  have h := abs_sub_abs_le_abs_sub v[p] Z
  rw [abs_of_nonneg hZ'] at h
  linarith only [h, err, hZ, mul_le_mul_of_nonneg_right hu hZ']

/-- Either warp's independently chosen rescale factor. -/
theorem factor_error {old c a p : Nat} {T : ℝ} (hT : 0 ≤ T) (hu : T ≤ 1024)
    (ho : (f32.ex false old).fin = true) (hc : (f32.ex false c).fin = true)
    (ho' : |v[old]| ≤ 1.001*T + 0.0001) (hc' : |v[c]| ≤ 1.001*T + 0.0001)
    (hm : v[old] ≤ v[c]) (ha : G .sub [old,c] a) (hp : Float.Holds .ex2 false [a] p) :
    let Z := exp ((v[old] - v[c])*log 2)
    (f32.ex false p).fin = true ∧ |v[p]| ≤ 1.001 ∧
      |v[p]-Z| ≤ (0.0000001*T + 0.000001)*Z + 1/2^145 := by
  intro Z
  have hb : |v[old] - v[c]| ≤ 2.002*T + 0.0002 := by
    linarith only [ho', hc', abs_sub v[old] v[c]]
  obtain ⟨fa, ra⟩ := Float.f32_sub ha ho hc (hb.trans (by linarith only [hu]))
  have hr := rounded hT hb ra
  have harg : v[a] ≤ 8 := by linarith only [(abs_le.mp hr).2, hu, hm]
  have hen : |v[a]*log 2 - (v[old]-v[c])*log 2| ≤ 0.00000009*T + 0.000000001 := by
    rw [← sub_mul, abs_mul, abs_of_pos log_pos]
    linarith only [mul_le_mul hr log_bounds.2 log_pos.le (by positivity), hT]
  have hZ : Z ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) log_pos.le)
  have hZ' : 0 ≤ Z := (Real.exp_pos _).le
  obtain ⟨fp, ep⟩ := power_gap fa harg hp hen (by linarith only [hu])
  have err : |v[p]-Z| ≤ (0.0000001*T + 0.000001)*Z + 1/2^145 :=
    ep.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hT]) hZ') le_rfl)
  refine ⟨fp, ?_, err⟩
  have h := abs_sub_abs_le_abs_sub v[p] Z
  rw [abs_of_nonneg hZ'] at h
  linarith only [h, err, hZ, mul_le_mul_of_nonneg_right hu hZ']

end Lachesis.SparseAttention
