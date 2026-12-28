import Kernels.FA4SplitContext.CorrHandshakePos

/-! # Occurrences through setup and the data-dependent rescale loop -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  (H : History c S p f a) (B : Block c) (t : S.Thread) {j u : Nat}


theorem marks_begin (warp : t.2.2.val/128=2) :
    Marks H B t 0 (startup c f t (t.2.2.val/32) ++ cue c p t B.b) := by
  rw [open_cue]
  refine .append (.quiet (quiet_front warp)) ?_
  rw [Nat.zero_add]
  have k := first_cursor H B t
  refine .sync (u:=0) (j:=0) (by decide) (by omega) ?_
    (.send (u:=0) (j:=0) (by omega) ?_ (.sync (u:=1) (j:=0) (by decide) (by omega) ?_
      (.quiet (by simp))))
  · rw [slotAt,if_pos rfl]
    omega
  · rw [ackAt,if_neg (by omega),if_pos (by omega)]
    omega
  rw [slotAt,if_pos rfl]
  omega

theorem marks_one {r : Nat} (lt : r < turns c B.b B.s) (hu : u<2) :
    Marks H B t (cursor H B (B.roundIndex r u) t) (one t (factors H B t r) u) := by
  let j := turns c B.b B.s-1-r
  have hj : j<turns c B.b B.s := by unfold j; omega
  have at_ : B.roundIndex r u = 2*j+u := rfl
  have move := advance H B t r hu
  rw [one,List.length_append,signal,List.length_cons,List.length_cons,List.length_nil] at move
  rw [one]
  refine .append ?_ ?_
  · refine .sync (u:=u) (j:=j+1) hu (by omega) ?_
      (.skip .load (.skip .meeting (.quiet ?_)))
    · rw [slotAt,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel,at_]
    split
    · simp
    exact quiet_sweep
  rw [signal,at_]
  refine .skip (.releaseOther (by omega) (by omega)) ?_
  interval_cases u
  · refine .send (u:=1) (j:=j) (by omega) ?_ (.quiet (by simp))
    rw [ackAt,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    rw [at_,Nat.add_zero] at move
    rw [Nat.add_zero]
    omega
  · refine .send (u:=0) (j:=j+1) (by omega) ?_ (.quiet (by simp))
    rw [ackAt,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    rw [at_,show 2*j+1+1=2*(j+1)+0 by omega] at move
    omega

theorem marks_series (le : j ≤ turns c B.b B.s) :
    Marks H B t (cursor H B (2*(turns c B.b B.s-j)) t) (series t (factors H B t) j) := by
  induction j with
  | zero => exact .quiet (by simp [series])
  | succ j ih =>
    have lt : j < turns c B.b B.s := le
    have next := ih lt.le
    have at0 : B.roundIndex j 0 = 2*(turns c B.b B.s-(j+1)) := by unfold roundIndex; omega
    have at1 : B.roundIndex j 1 = B.roundIndex j 0+1 := rfl
    have at2 : 2*(turns c B.b B.s-j) = B.roundIndex j 1+1 := by unfold roundIndex; omega
    rw [series,← at0]
    refine .append (marks_one H B t lt (by decide)) ?_
    rw [← advance H B t _ (by decide),← at1]
    refine .append (marks_one H B t lt (by decide)) ?_
    rw [← advance H B t _ (by decide),← at2]
    exact next

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.marks_series
