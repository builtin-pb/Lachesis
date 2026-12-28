import Kernels.FA4SplitContext.PartialInputs
import Kernels.FA4SplitContext.PartialInterval

/-! # The host split and its contribution to the complete row -/

namespace Lachesis.FA4SplitContext.Partial
open Front Finset
open FA4Causal (value)
open Lachesis.Float (bf16)

theorem identity (c : Call) (k : KLaunch) (b i h e s : Nat) (R Z : ℝ) :
    let E := Real.exp (Real.log 2 * R) / Z
    let W := term (score c k b i h) R
    let V := fun j => value bf16 (column c k b h e j)
    let S := Ico (64*low c b s) (stop c b s)
    let P := fun j => weight c k b i h j / Z
    let A := fun j => number c k .v (c.k b+j) h e
    let J := c.piece b (c.count b) s
    (∑ j ∈ S, W j)*E = (∑ j ∈ J, P j) ∧
    (∑ j ∈ S, W j * |V j|)*E = (∑ j ∈ J, P j * |A j|) ∧
    (∑ j ∈ S, W j * V j)*E = (∑ j ∈ J, P j * A j) := by
  intro E W V S P A J
  have eq (j : Nat) : W j*E = P j := by
    change ((2:ℝ)^score c k b i h j / (2:ℝ)^R) * (Real.exp (Real.log 2 * R) / Z) =
      (2:ℝ)^score c k b i h j / Z
    rw [←Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),←mul_div_assoc,div_mul_cancel₀ _ (by positivity)]
  have live (j : Nat) (hj : j ∈ S) : V j = A j := by
    have lt := (mem_Ico.mp hj).2.trans_le (min_le_left _ _)
    unfold V A
    rw [column,if_pos lt]
    rfl
  rw [show J = S from interval c b s]
  refine ⟨?_,?_,?_⟩ <;> rw [sum_mul]
  · exact sum_congr rfl (fun j _ => eq j)
  · exact sum_congr rfl fun j hj => by rw [live j hj,←eq j]; ring
  exact sum_congr rfl fun j hj => by rw [live j hj,←eq j]; ring

end Lachesis.FA4SplitContext.Partial
