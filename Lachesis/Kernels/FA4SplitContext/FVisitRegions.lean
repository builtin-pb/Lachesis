import Kernels.FA4SplitContext.FVisitControl

/-! # Dispatch and parity initializations -/
namespace Lachesis.FA4SplitContext.Tile.Visit
open Front Flow Combine.Control
open Dispatch (Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {n : Nat}

set_option maxRecDepth 65536 in
set_option maxHeartbeats 9500000 in
theorem transitions : (List.range 5309).all transition = true := by decide +kernel

theorem move (H : History c S p f a) (ht : t.1.val = 1)
    (reg : Live.Known gates (t.2.2.val/32) s) (step : Next (S.prog.env t) s r z)
    (le : s.pc < 5309) (lt : z.pc < 5309) {used : Bool}
    (ok : allowed (t.2.2.val/32) used (region s.pc)) :
    allowed (t.2.2.val/32) (last.contains s.pc || used) (region z.pc) := by
  have tr := List.all_eq_true.mp transitions _ (List.mem_range.mpr le)
  unfold transition at tr
  rcases Bool.or_eq_true_iff.mp tr with simple|test
  · have one := List.all_eq_true.mp simple _ (decoded_step H ht step).2.2.1
    simp only [sameOrExit,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq] at one
    rcases one with h|⟨h,eq⟩
    · omega
    rwa [h,Bool.false_or,← eq]
  have lim := (limits H ht).2
  have gate := List.all_eq_true.mp test (t.2.2.val/32) (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp (List.all_eq_true.mp gate _ (follow H ht reg step))
    used (by cases used <;> simp)
  rwa [ok,Bool.not_true,Bool.false_or] at h

end Lachesis.FA4SplitContext.Tile.Visit
