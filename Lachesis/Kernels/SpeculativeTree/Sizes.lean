import Kernels.SpeculativeTree.Contract

/-! # Bounds for the unsigned arithmetic before widening -/

namespace Lachesis.SpeculativeTree.Batch
open Front
variable {x : Batch} {k : KLaunch} {b p : Nat}

theorem row_lt (hb : b < x.size) (hp : p < x.nodes) : x.row b p < x.rows := by
  have hi := Nat.mul_le_mul_right x.nodes hb
  rw [Nat.succ_mul] at hi
  unfold row rows
  omega

theorem cell_lt {z : Nat} (hb : b < x.size) (hp : p < x.nodes) (hz : z < x.vocab) :
    x.cell b p z < x.rows * x.vocab := by
  have hi := Nat.mul_le_mul_right x.vocab (row_lt hb hp)
  rw [Nat.succ_mul] at hi
  unfold cell
  omega

namespace Inputs
variable (h : x.Inputs k)
include h

theorem sizes : 0 < x.size ∧ x.size ≤ 1024 ∧ 0 < x.nodes ∧ x.nodes ≤ 1024 := by
  obtain ⟨hp, hu⟩ := h.batch
  unfold rows at hp hu
  have hs := Nat.pos_of_mul_pos_right hp
  have hn := Nat.pos_of_mul_pos_left hp
  exact ⟨hs, (Nat.le_mul_of_pos_right _ hn).trans hu,
    hn, (Nat.le_mul_of_pos_left _ hs).trans hu⟩

theorem chunks : 32 ≤ x.chunks ∧ x.chunks ≤ 512 ∧
    x.vocab ≤ 4096 * x.chunks ∧ x.vocab ≤ 2097152 := by
  obtain ⟨lo, _, hi⟩ := h.width
  unfold Batch.chunks at hi ⊢
  omega

theorem rows32 : x.rows * x.vocab ≤ 2^31 :=
  show x.rows * x.vocab ≤ 1024 * 2097152 from Nat.mul_le_mul h.batch.2 h.chunks.2.2.2

theorem path_lt {i : Nat} (hb : b < x.size) (hd : i < x.depth) (hn : i < x.nodes) :
    b*x.depth+i < x.size*x.depth ∧ b*x.depth+i < 2^32 := by
  have hi := Nat.mul_le_mul_right x.depth hb
  rw [Nat.succ_mul] at hi
  have hle := Nat.mul_le_mul_right x.depth (show b ≤ x.size-1 by omega)
  have := h.depth.2.2
  omega

theorem slot_lt {c : Nat} (hb : b < x.size) (hc : c < x.chunks) :
    b*x.chunks+c < x.size*x.chunks ∧ x.size*x.chunks ≤ 1024*512 := by
  have hi := Nat.mul_le_mul_right x.chunks hb
  rw [Nat.succ_mul] at hi
  exact ⟨by omega, Nat.mul_le_mul h.sizes.2.1 h.width.2.2⟩

theorem vector_lt {c t : Nat} (hc : c < x.chunks) (ht : t < 1024) :
    4096*c + 4*t + 3 < 2^32 ∧
    (4096*c + 4*t < x.vocab → 4096*c + 4*t + 3 < x.vocab) := by
  obtain ⟨_, ⟨m, hm⟩, hi⟩ := h.width
  omega

end Inputs
end Lachesis.SpeculativeTree.Batch
