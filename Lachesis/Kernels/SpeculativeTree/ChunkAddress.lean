import Kernels.SpeculativeTree.PathFacts
import Kernels.SpeculativeTree.ChunkEvents

/-! # The active chunk lanes and their four aligned words -/

namespace Lachesis.SpeculativeTree.Chunk
open Front
variable {x : Batch} {b c u z : Nat} {k : KLaunch}

theorem path_info (h : x.Inputs k) (hb : b < x.size) :
    (path x b).stop < x.nodes ∧ (path x b).accepted.length ≤ x.depth - 1 ∧
    (x.depth - 1 = (path x b).accepted.length →
      ∀ z, ((path x b).stop,z) ∉ (path x b).rejected) := by
  have pf : PathFacts 0 x.nodes x.vocab (x.depth - 1) (path x b) :=
    pathFacts (h.trees b hb) h.sizes.2.2.1
  exact ⟨pf.stop,pf.cap,fun he z hm => (pf.marks _ z hm).2.2 rfl |>.ne he.symm⟩

theorem row_lt (h : x.Inputs k) (hb : b < x.size) : row x b < x.rows :=
  Batch.row_lt hb (path_info h hb).1

theorem off_lt (h : x.Inputs k) (hb : b < x.size) : row x b * x.vocab < 2^32 :=
  ((Nat.mul_le_mul_right _ (row_lt h hb).le).trans h.rows32).trans_lt (by decide)

theorem index_lt (h : x.Inputs k) (hb : b < x.size) (hc : c < x.chunks) (hu : u < 1024)
    (hv : base c u < x.vocab) {a : Tensor} (ha : a = .target ∨ a = .draft) :
    arrayIndex x b c u + 4 ≤ x.length a := by
  have h₁ := (h.vector_lt hc hu).2 hv
  have h₂ := Nat.mul_le_mul_right x.vocab (row_lt h hb)
  rw [Nat.succ_mul] at h₂
  rcases ha with rfl|rfl <;> simp only [Batch.length,arrayIndex,base] <;> omega

theorem index_aligned (h : x.Inputs k) (b c u : Nat) : 4 ∣ arrayIndex x b c u := by
  exact dvd_add (dvd_mul_of_dvd_right h.width.2.1 _) (by unfold base; omega)

theorem draft_zero (h : x.Inputs k) (hb : b < x.size)
    (hf : x.depth-1 = (path x b).accepted.length) (z : Nat) : token x b .draft z = 0 := by
  have no : ((path x b).stop,z) ∉ (path x b).rejected := by
    exact (path_info h hb).2.2 hf z
  simp [token,no]

theorem residual_word (hz : z < x.vocab) (b : Nat) :
    fp (.pick true false 2) (fp .sub (token x b .target z) (token x b .draft z)) 0 =
      weights x b z := by
  simp [weights,residual,hz,token]

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
   (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 1)

include H ht

theorem bounds :
    let x := calls (t.1.val/3)
    batch x t < x.size ∧ chunk x t < x.chunks ∧ t.2.2.val < 1024 := by
  have h := (H.thread_lt t).2.1 ht
  have pos := (H.inputs t.1).chunks.1
  exact ⟨(Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact h.1),
    Nat.mod_lt _ (by omega),h.2⟩

theorem token_lt {z : Nat} (hz : z < (calls (t.1.val/3)).vocab) (a : Tensor) :
    token (calls (t.1.val/3)) (batch (calls (t.1.val/3)) t) a z < 2^32 := by
  let x := calls (t.1.val/3)
  let b := batch x t
  have h := H.inputs t.1
  have hb := (bounds H ht).1
  have hp := (path_info h hb).1
  unfold token
  dsimp only
  split
  · rw [h.target _ hb _ hp _ hz]
    exact (H.input_word t.1 .target (x.cell b (path x b).stop z)
      (by simp) (Batch.cell_lt hb hp hz)).2
  · decide

end Lachesis.SpeculativeTree.Chunk
