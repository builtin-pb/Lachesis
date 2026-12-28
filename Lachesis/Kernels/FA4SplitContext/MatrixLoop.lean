import Kernels.FA4SplitContext.MatrixFirst
import Kernels.FA4SplitContext.MatrixMiddle
import Kernels.FA4SplitContext.MatrixTail

/-! # Exactly hi − lo pairs, including a singleton interval -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open Dispatch (Location)

variable {e : Env Reg Location} {n m x B i k j limit lo hi : Nat}
  {winner : Fin 32} {tail : List (Entry Location)}
  (text : OfText e forward.line 5309 0) (d : Device e x) (pick : e.elected full = some winner)

def rounds (e : Env Reg Location) (winner : Fin 32) (x : Nat) :
    Nat → Nat → Nat → List (Entry Location)
  | k, j, 0 => lastPair e winner x k j
  | k, j, t+1 => lower e winner x k j ++ upper e winner x k j ++
      rounds e winner x (k+1) (j+1) t

def visit (e : Env Reg Location) (winner : Fin 32) (x i k turns : Nat) :=
  initialScores e winner x i k ++ nextScores e winner x i k ++ rounds e winner x k 0 turns

private def branch (t : Nat) := if t = 0 then 2062 else 1803
private def state (B i k j limit t : Nat) :=
  if t = 0 then value B i k j else loop B i k j limit

include text d pick

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
private theorem phases_walk {t : Nat} (count : j+t = limit) (bound : limit < 1024)
    (next : Walk e n 2152 (m+14*t+12) (finished B i (k+t+1)) tail) :
    Walk e (n+90+259*t) (branch t) m (state B i k j limit t)
      (rounds e winner x k j t ++ tail) := by
  induction t generalizing k j m with
  | zero => exact last_values text d pick next
  | succ t ih =>
    rw [rounds,List.append_assoc,List.append_assoc,
      show n+90+259*(t+1) = n+90+259*t+1+125+133 by omega]
    refine lower_step text d pick ?_
    refine upper_step text d pick (by omega) bound ?_
    rw [show m+14*(t+1)+12 = m+7+7+14*t+12 by omega,
        show k+(t+1)+1 = k+1+t+1 by omega] at next
    have follow := ih (k:=k+1) (j:=j+1) (m:=m+7+7) (by omega) next
    unfold branch state at follow
    by_cases z : t = 0
    · rw [if_pos z,if_pos z] at follow
      refine Go.past (w:=ind (j+1 ≠ limit)) text rfl rfl rfl (ind_zero (by omega)) ?_
      refine Go.sel ?_ follow
      repeat' first | exact True.intro | refine And.intro rfl ?_
    · rw [if_neg z,if_neg z] at follow
      refine Go.taken (w:=ind (j+1 ≠ limit)) text rfl rfl rfl (ind_ne.mpr (by omega)) ?_
      refine Go.sel ?_ follow
      repeat' first | exact True.intro | refine And.intro rfl ?_

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1300000 in
theorem visit_walk (lt : lo < hi) (le : hi ≤ 1024) (eq : limit = hi-lo-1)
    (next : Walk e n 2152 (m+8+14*limit+12) (finished B i (k+limit+1)) tail) :
    Walk e (n+90+259*limit+195) 1608 m (first B i k lo hi)
      (visit e winner x i k limit ++ tail) := by
  simp only [visit,List.append_assoc]
  refine firstZero text d pick ?_
  refine firstOne text d pick ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=limit) text rfl rfl rfl rfl rfl (by rw [a_add,a_not]; omega) ?_
  refine Go.alu (w:=ind (limit = 0)) text rfl rfl rfl rfl rfl
    (by rw [a_lts,toInt_small (by omega),toInt_small (by decide)]
        unfold ind; split <;> split <;> omega) ?_
  refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  have follow := phases_walk (k:=k) (j:=0) (t:=limit) (limit:=limit) (m:=m+8)
    text d pick (Nat.zero_add _) (by omega) next
  unfold branch state at follow
  by_cases z : limit = 0
  · rw [if_pos z,if_pos z] at follow
    refine Go.taken (w:=ind (limit=0)) text rfl rfl rfl (ind_ne.mpr z) ?_
    refine Go.sel ?_ (Go.mono follow (by omega))
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · rw [if_neg z,if_neg z] at follow
    refine Go.past (w:=ind (limit=0)) text rfl rfl rfl (ind_zero z) ?_
    refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.sel ?_ follow
    repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.visit_walk
