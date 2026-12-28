import Kernels.SpeculativeTree.ChunkOrdinal

/-! # Times of words within a reused shared plane -/
namespace Lachesis.SpeculativeTree.Chunk
open Front
variable {S : Launches} {x : Batch} {t : S.Thread} {s g i m : Nat}

set_option maxHeartbeats 800000 in
theorem store_phase (x : Batch) (ht : t.2.2.val%32 = 0) (hs : s < 3) :
    phaseAt x t (storeAt x t s) = 2*s ∧ ¬barrierAt x t (storeAt x t s) := by
  interval_cases s <;>
    simp [phaseAt,barrierAt,meetAt,storeAt,at231,at222,at179,at150,at107,leaderCost,ht] <;>
    first | omega | split_ifs <;> omega

set_option maxHeartbeats 1200000 in
theorem read_phase (x : Batch) (ht : t.2.2.val = 0) (hs : s < 3) (hg : g < 9) :
    phaseAt x t (readAt x t s g) = 2*s+1 ∧ ¬barrierAt x t (readAt x t s g) := by
  have lt : g + firstWord g ≤ 36 := by interval_cases g <;> decide
  interval_cases s <;>
    simp [phaseAt,barrierAt,meetAt,readAt,readStart,at231,at222,at179,at150,at107,ht,
      readerCost,leaderCost] <;> split_ifs <;> omega

theorem output_phase (x : Batch) (t : S.Thread) (hs : s < 3) :
    phaseAt x t (outputAt x t s) = 5 := by
  interval_cases s <;>
    simp [phaseAt,meetAt,outputAt,at274,at231,at222,at179,at150,at107] <;>
    split_ifs <;> omega

theorem after_phase (h : phaseAt x t i = 4) (hbar : barrierAt x t i) :
    i = meetAt x t 15 := by
  unfold phaseAt at h
  rcases hbar with h1|h1|h1|h1|h1 <;> split_ifs at h <;> omega

theorem read_slot (w : Nat) (lo : 0 < w) (hi : w < 32) :
    group w < 9 ∧ firstWord (group w) ≤ w ∧ w-firstWord (group w) < width (group w) := by
  interval_cases w <;> decide

theorem read_offset (hg : g < 9) (hj : i < width g) :
    firstWord g + i < 32 := by
  interval_cases g <;> simp [firstWord,width] at * <;> omega

end Lachesis.SpeculativeTree.Chunk
