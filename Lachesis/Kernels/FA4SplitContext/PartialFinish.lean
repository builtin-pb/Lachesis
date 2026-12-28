import Kernels.FA4SplitContext.PartialRestored

/-! # The forward mass and joint numerator estimates on the caller's scale -/

namespace Lachesis.FA4SplitContext.Partial.Totals
set_option maxRecDepth 4096
open FA4Causal (value G)
open Lachesis.Float (f32)
local notation "v[" x "]" => value f32 x
variable {B κ M R D A O Z : ℝ} {d n s r x l : Nat}

theorem log_bound (h : Totals B κ M R D A O d n)
    (ref : |Real.log D + Real.log 2*R| ≤ κ+12)
    (dev : |v[l]-(Real.log v[d]+Real.log 2*R)| ≤ (149+1.45*κ)/2^24) :
    |v[l]| ≤ κ + 13 := by
  have ratio := h.denominator_ratio
  have plus := Real.log_le_sub_one_of_pos (div_pos h.positive h.pos)
  have minus := Real.log_le_sub_one_of_pos (div_pos h.pos h.positive)
  rw [Real.log_div h.positive.ne' h.pos.ne'] at plus
  rw [Real.log_div h.pos.ne' h.positive.ne'] at minus
  have high : v[d]/D ≤ 1.01 := (div_le_iff₀ h.pos).mpr ratio.2
  have low : D/v[d] ≤ 1.02 := (div_le_iff₀ h.positive).mpr (by linarith only [ratio.1,h.pos])
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp dev).1,(abs_le.mp dev).2,
    (abs_le.mp ref).1,(abs_le.mp ref).2,plus,minus,high,low,h.small])

theorem published (h : Totals B κ M R D A O d n)
    (pos : 0 < Z) (ref : |Real.log D + Real.log 2*R| ≤ κ+12)
    (log : (f32.ex false l).fin ∧
      |v[l]-(Real.log v[d]+Real.log 2*R)| ≤ (149+1.45*κ)/2^24)
    (out : (f32.ex false x).fin ∧
      |v[x]*v[d]-v[n]| ≤ 5/2^24*|v[n]|+0.001/2^24*M*D) :
    let E := Real.exp (Real.log 2*R) / Z
    Error.Piece B κ M Z (D*E) (A*E) (O*E) l x := by
  intro E
  let U := Real.exp (v[l]-Real.log 2*R)
  have pe : 0 < E := by unfold E; positivity
  have eq : Real.exp v[l] / Z = U*E := by
    unfold U E
    rw [←mul_div_assoc,←Real.exp_add,sub_add_cancel]
  have dev := h.restored log.2
  refine ⟨log.1,out.1,h.log_bound ref log.2,h.out_bound out.2,?_,?_⟩
  · rw [eq,←sub_mul,abs_mul,abs_of_pos pe,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.mass_charge dev) pe.le
  rw [eq,←mul_assoc,←sub_mul,abs_mul,abs_of_pos pe]
  refine (mul_le_mul_of_nonneg_right (h.numerator_charge out.2 dev) pe.le).trans ?_
  exact le_of_eq (by ring)

end Lachesis.FA4SplitContext.Partial.Totals
