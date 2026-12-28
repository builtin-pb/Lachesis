import Kernels.FA4Backward.Main.LoadReadStatsTag

/-! # Statistics copy positions relative to the empty poll -/

namespace Lachesis.Backward.Main.Load
open Front Setup

set_option maxHeartbeats 190000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread} {i pc pc' x n : Nat} {l : List Act}

private theorem send_stat (z : Feed) (stat : z.localWord = true) :
    z.sendAt true D t i 1 = z.pollAt true D t i + (if i = 0 then 4 else 5) := by
  have nq : z ≠ .qt := fun eq => by subst z; cases stat
  simp only [Feed.sendAt,Feed.send,Feed.pollAt,Feed.nFull_eq,nq,ne_eq,not_false_eq_true,and_true,stat,Nat.one_ne_zero,↓reduceIte]
  split_ifs <;> omega

theorem markedLog (h : Active D t) (hw : warp t = 13) (hi : i < work D t)
    (a : Nat) (eq : a = firstTile D t + i)
    (phase : Phase.odd .parity x = (i%2 == 0))
    (front : Labeled D t n l) (here : n+l.length = Feed.log.pollAt true D t i) :
    Labeled D t n (l ++ (statArm D t pc 32 x i) ++
      stats D t pc' .log₂ a 214016 32) := by
  rw [eq]
  refine Tagged.append (Tagged.append front
    (label_stats (pc:=pc) h hw .log rfl hi phase here)) ?_
  apply label_log h hw hi
  intro el
  have width : Feed.pickWidth D t = 2 := ite_eq_left el
  rw [send_stat .log rfl,List.length_append]
  cases i <;> simp only [statArm,List.length_cons,Segment.expect_width,width,Nat.succ_ne_zero,↓reduceIte] <;> omega

theorem markedDot (h : Active D t) (hw : warp t = 13) (hi : i < work D t)
    (a : Nat) (eq : a = firstTile D t + i)
    (phase : Phase.odd .parity x = (i%2 == 0))
    (front : Labeled D t n l) (here : n+l.length = Feed.dot.pollAt true D t i) :
    Labeled D t n (l ++ (statArm D t pc 48 x i) ++
      stats D t pc' .dot a 214528 48) := by
  rw [eq]
  refine Tagged.append (Tagged.append front
    (label_stats (pc:=pc) h hw .dot rfl hi phase here)) ?_
  apply label_dot h hw hi
  intro el
  have width : Feed.pickWidth D t = 2 := ite_eq_left el
  rw [send_stat .dot rfl,List.length_append]
  cases i <;> simp only [statArm,List.length_cons,Segment.expect_width,width,Nat.succ_ne_zero,↓reduceIte] <;> omega

end Lachesis.Backward.Main.Load
