import Kernels.FA4SplitContext.SoftSpan
import Kernels.FA4SplitContext.SoftTestIndex

/-! # Meeting counts before each softmax handoff

Ten meetings per iteration, even on the elected lane. The correction
gate follows the two score loads. The acknowledgment wait follows
the last meeting of the iteration. -/
namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Tile
open Dispatch (Location)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {B : Block c} {D : Transcript} {j k i : Nat}
  {xs ys : List (Entry Location)}

theorem meetings_mono (xs : List (Entry Location)) (lt : i ≤ j) :
    meetings (xs.take i) ≤ meetings (xs.take j) := by
  conv_rhs => rw [← Nat.add_sub_of_le lt,List.take_add,W15.meetings_append]
  exact Nat.le_add_right _ _

theorem strip (hj : j < size B) (hk : k ≤ width f t) :
    ((trace p f t B D).drop (atBlock p f t B j)).take k = (turn f t D j).take k := by
  apply List.ext_getElem?
  intro i
  rcases lt_or_ge i k with lt|ge
  · rw [List.getElem?_take_of_lt lt,List.getElem?_take_of_lt lt,List.getElem?_drop]
    have bound : i < (turn f t D j).length := by rw [turn_size]; omega
    exact (in_turn hj (List.getElem?_eq_getElem bound)).trans (List.getElem?_eq_getElem bound).symm
  rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
    List.getElem?_eq_none (by rw [List.length_take]; omega)]

variable (H : History c S p f a) (ht : t.1.val=1)
include H ht

theorem block_rank (hj : j ≤ size B) :
    meetings ((trace p f t B D).take (atBlock p f t B j)) = ordinal t B j := by
  induction j with
  | zero =>
    rw [trace,List.append_assoc,atBlock,Nat.zero_mul,Nat.add_zero,
        List.take_append_of_le_length le_rfl,List.take_length,priorBlock,List.append_assoc,
        W15.meetings_append,starting H ht rfl]
    have pos := (extent B H.contract).1
    unfold ordinal origin launched choices prior
    rw [if_neg (by omega : size B ≠ 0)]
    split <;> rfl
  | succ j ih =>
    rw [← next_block,List.take_add,W15.meetings_append,ih (by omega),
      strip (by omega) le_rfl,← turn_size (D:=D) (j:=j),List.take_length,turn_count,next_ordinal]

theorem score_rank (hj : j < size B) :
    meetings ((trace p f t B D).take (scoreAt p f t B j)) = ordinal t B j := by
  rw [scoreAt,List.take_add,W15.meetings_append,block_rank H ht hj.le,
    strip hj (by have := width_le (f:=f) (t:=t); split <;> omega)]
  cases j <;> rfl

omit H ht in
private theorem report_drop (pos : 0 < size B) :
    (trace p f t B D).drop (atBlock p f t B (size B)) =
      report t B D ++ pickup t c.batch 0 (0+size B) := by
  have len : (priorBlock p f t B ++ (openBlock f t D 0 0 ++
      more f t D 0 0 0 (size B-1))).length = atBlock p f t B (size B) := by
    have h := blocks_size (f:=f) (D:=D) (t:=t) pos
    rw [blocks,List.length_append] at h
    rw [List.length_append,atBlock]
    have q : (report t B D).length=3 := rfl
    omega
  rw [trace,blocks,←List.append_assoc (priorBlock p f t B),←len,
    List.append_assoc _ (report t B D),List.drop_left]

theorem gate_rank (hj : j < size B+1) :
    meetings ((trace p f t B D).take (gateAt p f t B j)) =
      ordinal t B j + (if j=size B then 0 else 2) := by
  rw [gateAt,List.take_add,W15.meetings_append,block_rank H ht (by omega)]
  split
  · subst j
    rw [report_drop (extent B H.contract).1]
    rfl
  rw [strip (by omega) (le_trans (by decide : 6 ≤ 18) width_le)]
  cases j <;> rfl

theorem wake_rank (hj : j < size B+1) :
    meetings ((trace p f t B D).take (wakeAt p f t B (j+1))) =
      ordinal t B j + (if j=size B then 1 else 10) := by
  by_cases end_ : j=size B
  · subst j
    rw [wakeAt,if_pos rfl,if_pos rfl,List.take_add,W15.meetings_append,
        block_rank H ht le_rfl,report_drop (extent B H.contract).1]
    rfl
  have eq : wakeAt p f t B (j+1)+1 = atBlock p f t B (j+1) := by
    rw [wakeAt,if_neg end_,← next_block]
    have := width_le (f:=f) (t:=t)
    omega
  have rank := block_rank (D:=D) (t:=t) (B:=B) (j:=j+1) H ht (by omega)
  rw [←eq,List.take_add_one,W15.meetings_append,wake_get (extent B H.contract).1
    (by omega : j+1 < size B+2),← next_ordinal] at rank
  rw [if_neg end_]
  exact rank

end Lachesis.FA4SplitContext.Soft
#print axioms Lachesis.FA4SplitContext.Soft.wake_rank
