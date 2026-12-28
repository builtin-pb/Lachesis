import Kernels.SpeculativeTree.ReadView
import Kernels.SpeculativeTree.FinePhaseInput

/-! # Global sources named in a final-stage plan -/
namespace Lachesis.SpeculativeTree.History
open Front Exec Chunk
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t : S.Thread}
  {y m v : Nat} {ls : List Location}

include H in
theorem final_view (ht : t.1.val%3 = 2) (h : Fine.Answer (calls (t.1.val/3)) t y m ls v)
    (hit : ∃ κ m b, (κ,Loc.heap m b) ∈ ls) :
    ReadView (calls (t.1.val/3)) t ls := by
  have hb := ((H.thread_lt t).2.2 ht).1
  cases h with
  | shared h =>
    cases h <;> simp [FinalShared.bytes,AllReduce.sharedBytes,Fine.byte] at hit
  | minimum => simp [FinalShared.bytes,AllReduce.sharedBytes] at hit
  | argument => simp [paramBytes] at hit
  | @metadata i h =>
    exact .metadata (by omega) hb h (by split <;> simp)
  | coin =>
    exact .input (a:=.finalCoin) (i:=t.2.1.val) hb
      (H.input_word t.1 .finalCoin _ (by simp) hb).1 (by simp [CanWrite])
  | plane h hs => exact .plane ht hb h hs
  | token h hv => exact H.token_view (by omega) hb h hv

end Lachesis.SpeculativeTree.History
