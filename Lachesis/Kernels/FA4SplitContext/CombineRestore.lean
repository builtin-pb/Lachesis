import Kernels.FA4SplitContext.CombineRunning
import Kernels.FA4SplitContext.CombineAssemble

/-! # The loop estimate, carried back to the scale of the whole numerator -/

namespace Lachesis.FA4SplitContext.Combine
set_option maxRecDepth 4096
open Front Finset
open FA4Causal (value)
open Lachesis.Float (f32)
local notation "v[" x "]" => value f32 x
variable {c : Call} {p f a : Launched} {b d u : Nat} {κ B Z M W : ℝ} {R : Replies}
    {X : Nat → Nat} {P V q r : Nat → ℝ}

theorem Estimate.restore (estimate : Estimate κ M (∑ s ∈ range d, q s*v[X s])
    (∑ s ∈ range d, q s*|v[X s]|) d u) (pos : 0 < W)
    (exact_scale : ∀ s < d, q s*W = r s) :
    |v[u]*W - ∑ s ∈ range d, v[X s]*r s| ≤
    (6.6*κ+132+2*d)/2^24*(∑ s ∈ range d, |v[X s]| *r s) + d/2^39*M*W := by
  have eq (F : Nat → ℝ) : (∑ s ∈ range d, q s*F s)*W = ∑ s ∈ range d, F s*r s := by
    rw [sum_mul]
    exact sum_congr rfl (fun s hs => by rw [mul_comm (q s),mul_assoc,exact_scale _ (mem_range.mp hs)])
  have dev := mul_le_mul_of_nonneg_right estimate.error (abs_nonneg W)
  rw [←abs_mul,sub_mul,eq (fun s => v[X s]),abs_of_pos pos,add_mul,
    mul_assoc _ (∑ s ∈ range d, q s*|v[X s]|),eq (fun s => |v[X s]|)] at dev
  exact dev

theorem Pieces.numerator (h : Pieces c b R X P V B κ M Z) (H : Host c p f a)
    (hb : b < c.batch) (pos : 0 < Z) (p0 : ∀ j, 0 ≤ P j)
    (one : ∑ j ∈ range (c.nk b), P j = 1) (hm : 0 ≤ M)
    (hB : 1 ≤ B) (hB' : B ≤ 1024) (hk : 0 ≤ κ) (hu : κ ≤ 1024)
    (estimate : Estimate κ M (∑ s ∈ range (c.count b), q s*v[X s])
      (∑ s ∈ range (c.count b), q s*|v[X s]|) (c.count b) u)
    (wp : 0 < W) (hw : W ≤ 2)
    (exact_scale : ∀ s < c.count b, q s*W = restored R (c.count b) Z s) :
    |v[u]*W - ∑ j ∈ range (c.nk b), P j*V j| ≤
      Error.numerator B κ (c.count b)*(∑ j ∈ range (c.nk b), P j*|V j|) + 2.8*B/2^24*M := by
  obtain ⟨signed,absolute⟩ := h.forward H hb pos p0 one
  have lim : (c.count b : ℝ) ≤ 9 := by exact_mod_cast (h.logs H).small
  have non : 0 ≤ ∑ j ∈ range (c.nk b), P j*|V j| :=
    sum_nonneg fun j _ => mul_nonneg (p0 j) (abs_nonneg _)
  exact budget hB hB' hk hu (Nat.cast_nonneg _) lim hw hm non signed absolute
    (estimate.restore wp exact_scale)

end Lachesis.FA4SplitContext.Combine
