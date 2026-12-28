import Kernels.FA4SplitContext.CombineCenter
import Kernels.FA4SplitContext.CombinePiece

/-! # Normalizing the real exponentials of the partial log words

W is their total on the reference scale, before the butterfly and
rounding. The signed sum of partial vectors uses these same masses.
-/

namespace Lachesis.FA4SplitContext.Combine
set_option maxRecDepth 4096
open Finset
open FA4Causal (value)
open Lachesis.Float (f32)
local notation "v[" x "]" => value f32 x
variable {κ A B Z : ℝ} {R : Replies} {d j : Nat}

noncomputable def restored (R : Replies) (d : Nat) (Z : ℝ) (j : Nat) :=
  Real.exp (value f32 (R.padded d j)) / Z

theorem Center.rescale (g : Center R d A) (h : Logs R d κ) (pos : 0 < Z) :
    let T := totalMass R d A
    let W := ∑ j ∈ Finset.range d, restored R d Z j
    0 < W ∧ Real.log T + A = Real.log Z + Real.log W ∧
      ∀ j < d, term R d A j / T * W = restored R d Z j := by
  intro T W
  have ht : 0 < T := zero_lt_one.trans_le (g.range h).1
  have ha := Real.exp_pos A
  have scale (j : Nat) (hj : j < d) : term R d A j * Real.exp A / Z = restored R d Z j := by
    rw [term,if_pos hj,Real.exp_sub,div_mul_cancel₀ _ ha.ne']
    rfl
  have eq : T * Real.exp A / Z = W := by
    unfold T W totalMass
    rw [sum_mul,sum_div]
    exact sum_congr rfl (fun j hj => scale j (mem_range.mp hj))
  rw [←eq]
  refine ⟨by positivity,?_,?_⟩
  · rw [Real.log_div (mul_pos ht ha).ne' pos.ne',Real.log_mul ht.ne' ha.ne',Real.log_exp]
    ring
  intro j hj
  rw [←scale j hj]
  field_simp

theorem Center.logZ (g : Center R d A) (h : Logs R d κ) (hu : κ ≤ 1024)
    {W : ℝ} (eq : Real.log (totalMass R d A) + A = Real.log Z + Real.log W)
    (small : |Real.log W| ≤ 1) : |Real.log Z| ≤ 2048 := by
  obtain ⟨lo,hi⟩ := g.range h
  have tm := Real.log_nonneg lo
  have bound := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le lo)
  exact abs_le.mpr (by constructor <;> linarith only [tm,bound,hi,eq,hu,(abs_le.mp small).1,
    (abs_le.mp small).2,(abs_le.mp (g.bound h)).1,(abs_le.mp (g.bound h)).2])

theorem mass_range {W : ℝ} (hB : B ≤ 1024) (hu : κ ≤ 1024) (pos : 0 < W)
    (h : |W-1| ≤ Error.mass B κ) : W ≤ 2 ∧ |Real.log W| ≤ 1 := by
  unfold Error.mass at h
  have lo : 1/2 ≤ W := by linarith only [(abs_le.mp h).1,hB,hu]
  have hi : W ≤ 2 := by linarith only [(abs_le.mp h).2,hB,hu]
  have minus := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [Real.log_inv,inv_eq_one_div] at minus
  have inv : 1/W ≤ 2 := (div_le_iff₀ pos).mpr (by linarith only [lo])
  exact ⟨hi,abs_le.mpr (by constructor <;> linarith only [minus,inv,
    Real.log_le_sub_one_of_pos pos,hi])⟩

end Lachesis.FA4SplitContext.Combine
