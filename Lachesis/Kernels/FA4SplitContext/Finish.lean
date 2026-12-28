import Kernels.FA4SplitContext.Mass
import Kernels.FA4SplitContext.TileVisits
import Kernels.FA4Causal.CloseSum

/-! # The final rounding and the caller's row bound

W is the sum of the real exponentials of the FP32 partial logs
divided by the exact mass. The numerator inequality is joint with
that sum. It never divides an error estimate by a small individual split.
-/

namespace Lachesis.FA4SplitContext.Error
open Front Finset
open FA4Causal (value Half greatest)
open Lachesis.Float (f32 bf16)

variable {c : Call} {p f a : Launched} {b i h e o l : Nat}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem finish (H : Host c p f a) (hb : b < c.batch)
    (next :
      let κ := size c f.ℓ b i h
      let Z := ∑ j ∈ range (c.nk b), weight c f.ℓ b i h j
      let P := fun j => weight c f.ℓ b i h j / Z
      let V := fun j => number c f.ℓ .v (c.k b+j) h e
      let M := max (1/2^104) (greatest (c.nk b) fun j => |V j|)
      let B : ℝ := c.width b (c.count b)
      κ ≤ 2^10 →
      ∃ (W : ℝ) (x : Nat), 0 ≤ κ ∧ |W-1| ≤ mass B κ ∧
        (f32.ex false x).fin ∧ |value f32 x| ≤ 2^127 ∧ Half x o ∧
        |value f32 x * W - ∑ j ∈ range (c.nk b), P j * V j| ≤
          numerator B κ (c.count b) * (∑ j ∈ range (c.nk b), P j * |V j|) + 2.8 * B/2^24*M ∧
        (f32.ex false l).fin ∧ |value f32 l - (Real.log Z + Real.log W)| ≤
          (180 + 2*κ + 3*|Real.log Z|)/2^24) :
    Close c f.ℓ b i h e (c.count b) o l := by
  unfold Close
  intro J Z V O A M L B κ hk
  obtain ⟨W,x,hk0,hw,hx,hx',ho,hn,hl,hl'⟩ := next hk
  obtain ⟨fin,err,_⟩ := ho.error hx hx'
  obtain ⟨_,_,ha⟩ := whole H hb f.ℓ i h e
  have d := H.count_bounds b
  have hd : (c.count b : ℝ) ≤ 9 := by exact_mod_cast d.2.trans H.splits_bounds.2
  have ub := (H.block_bounds hb (s := 0) d.1).2.2.2.2.1
  have hu : B ≤ 1024 := by unfold B; exact_mod_cast ub
  have lo : 0 ≤ B := by unfold B; positivity
  have hm : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have kv : κ ≤ 1024 := hk.trans (by norm_num)
  refine ⟨fin,hl,?_,log_sum lo hu hk0 kv hw hl'⟩
  have out := ratio lo hu hk0 kv hd hm ha hw hn err
  have norm (v : Nat → ℝ) : (∑ j ∈ J, weight c f.ℓ b i h j / Z * v j) =
      (∑ j ∈ J, weight c f.ℓ b i h j * v j) / Z := by
    simp_rw [div_mul_eq_mul_div, sum_div]
  rw [norm V,norm (fun j => |V j|)] at out
  exact out

end Lachesis.FA4SplitContext.Error

#print axioms Lachesis.FA4SplitContext.Error.finish
