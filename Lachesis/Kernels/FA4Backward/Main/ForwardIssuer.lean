import Kernels.FA4Backward.Main.ForwardEdges
import Kernels.FA4Backward.Main.ForwardGap

/-! # Score and dP credits require the issuer warp to have moved on -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load Main.Bundle
open Issuer (warm a1114 a1208 a1398 turn report waitAt)

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {i k : Nat}

private theorem idleIssue (D : Setup S) (t u : S.Thread) (i : Nat)
    (el : lane u = leader D u) :
    meter (turn D t i) (Pulse.joined D t i) <
      meter (turn D u i) (Pulse.joined D u i+3) := by
  have eq : (a1114 D t i ++ a1208 D t i).filterMap point =
      (a1114 D u i ++ a1208 D u i).filterMap point := by
    simp only [a1114,a1208,waitAt,Act.poll,Issuer.after,a1117,aK,a1210,a1280,
      Chunks.score,Chunks.kv,report,picked,List.filterMap_append,gate_points,List.filterMap_cons,
      List.filterMap_nil,dq_points,eight_points,Act.commitBoth,fixed,elect,
      together]
    simp only [point,ite_self]
  unfold turn Pulse.joined
  rw [split_meter]
  unfold meter
  rw [List.take_left,eq]
  exact Nat.add_lt_add_left (show 0 < 1 from Nat.zero_lt_one) _

private theorem at_warm_end (D : Setup S) (t u : S.Thread)
    (el : lane u = leader D u) :
    meter (warm D t ++ [waitAt t 320 0]) (Pulse.first72 D t) <
      meter (warm D u ++ [waitAt u 320 0]) (Pulse.first72 D u+3) := by
  unfold warm
  apply Gap.lt
  iterate 2 apply Gap.late
  rw [List.append_assoc _ _ (a1026 D t),List.append_assoc _ _ (a1026 D u)]
  refine Gap.head ?_ ?_ ?_ ?_ Nat.zero_lt_one
  · simp [Pulse.first72,Pulse.initial88,Load.Feed.usingTile] <;> omega
  · simp [Pulse.first72,Pulse.initial88,Load.Feed.usingTile] <;> omega
  · simp only [a887,a960,Chunks.score,report,picked,List.filterMap_append,gate_points,
      List.filterMap_cons,List.filterMap_nil,eight_points,Act.commitBoth,elect,together,
      waitAt,Act.poll,Issuer.after,fixed]
    simp only [point,ite_self]
  simp only [a1026,List.length_append,List.length_cons,List.length_nil]
  omega

private theorem advance_score (sw : SameWarp t u) (el : lane u = leader D u)
    (hi : i < work D t) :
    meter ((mmaBook D t).turn (i-1)) (Pulse.wait72 D t i) <
      meter ((mmaBook D u).turn (i-1)) (Pulse.wait72 D u i + 3) := by
  rcases i with _|_|i
  · exact Nat.zero_lt_one
  · exact at_warm_end D t u el
  simp only [mmaBook,work_eq D sw.2.1,Book.sandwich,Nat.add_sub_cancel,Pulse.wait72,
    ite_eq_left (show i < work D u-1 by rw [← work_eq D sw.2.1]; omega)]
  exact idleIssue D t u i el

private theorem missed (D : Setup S) (u : S.Thread) (i : Nat) (hi : i < work D u) :
    (mmaBook D u).baseAt (i-1) + (Pulse.wait72 D u i + 3) ≤ Pulse.sendAt D u 64 i 0 := by
  cases i with
  | zero =>
    change _ + 4 ≤ (mmaBook D u).baseAt 0 + (4 + _)
    exact Nat.add_le_add_left (Nat.le_add_right _ _) _
  | succ i =>
    change _ ≤ (mmaBook D u).baseAt (i+1) + Pulse.send D u 64 (i+1) 0
    have low : (Pulse.wait72 D u (i+1) + 2) < ((mmaBook D u).turn i).length := by
      cases i with
      | zero =>
        simp only [mmaBook,Book.sandwich,Pulse.wait72,Pulse.first72,Pulse.initial88,
          Load.Feed.usingTile,↓reduceIte,warm,List.length_append,List.length_cons,List.length_nil,
          a1026]
        omega
      | succ i =>
        simp only [mmaBook,Book.sandwich,ite_eq_left (show i < work D u-1 from by omega),
          Pulse.wait72,Pulse.joined,turn,a1398,report,picked,List.length_append,List.length_cons,
          List.length_nil]
        omega
    have sep := (mmaBook D u).apart (Nat.lt_succ_self i) low
    rw [Nat.add_sub_cancel]
    simp only [Nat.succ_eq_add_one] at sep
    omega

theorem score_free (sw : SameWarp t u) (hw : Pulse.issuing t)
    (hi : i < work D t) (el : lane u = leader D u) :
    slot D t (Pulse.at72 D t i) < slot D u (Pulse.sendAt D u 64 i 0) := by
  refine mma_across sw hw (show i-1 ≤ work D t by omega)
    (List.getElem?_eq_some_iff.mp (Pulse.get72 hi.le)).1.le
    (advance_score sw el hi) (missed D u i ?_)
  rw [← work_eq D sw.2.1]
  exact hi

private theorem advance_grad (sw : SameWarp t u) (el : lane u = leader D u)
    (hi : i < work D t) :
    meter ((mmaBook D t).turn i) (Pulse.wait88 D t i) <
      meter ((mmaBook D u).turn i) (Pulse.wait88 D u i + 3) := by
  cases i with
  | zero =>
    simp only [mmaBook,Book.sandwich,warm,Pulse.wait88]
    apply Gap.lt
    iterate 5 apply Gap.late
    rw [List.append_assoc _ _ (a960 D t), List.append_assoc _ _ (a960 D u)]
    refine Gap.head ?_ ?_ ?_ ?_ Nat.zero_lt_one
    · simp [Pulse.initial88,Load.Feed.usingTile] <;> omega
    · simp [Pulse.initial88,Load.Feed.usingTile] <;> omega
    · simp only [a887,Chunks.score,report,picked,List.filterMap_append,gate_points,
        List.filterMap_cons,List.filterMap_nil,eight_points,Act.commitBoth,elect,together,
        waitAt,Act.poll,Issuer.after,fixed]
      simp only [point,ite_self]
    simp only [a960,List.length_append,List.length_cons,List.length_nil]
    omega
  | succ i =>
    have steady : i < work D u-1 := by rw [← work_eq D sw.2.1]; omega
    simp only [mmaBook,Book.sandwich,work_eq D sw.2.1,Pulse.wait88,
      Load.Feed.usingTile,ite_eq_left steady,turn,a1114]
    apply Gap.lt
    iterate 3 apply Gap.late
    have join (x y : List Act) (a b : Act) :
        x ++ [a] ++ [b] ++ y = x ++ ([a] ++ ([b] ++ y)) := by
      simp only [List.append_assoc]
    rw [join _ (aK D t _ _),join _ (aK D u _ _)]
    refine Gap.head ?_ ?_ ?_ ?_ Nat.zero_lt_one
    · simp <;> omega
    · simp <;> omega
    · simp only [a1117,Chunks.score,report,picked,List.filterMap_append,gate_points,
        List.filterMap_cons,List.filterMap_nil,eight_points,Act.commitBoth,elect,together,
        waitAt,Act.poll,Issuer.after,fixed]
      simp only [point,ite_self]
    simp only [aK,List.length_append,List.length_cons,List.length_nil]
    omega

theorem grad_free (sw : SameWarp t u) (hw : Pulse.issuing t)
    (hi : i < work D t) (el : lane u = leader D u) :
    slot D t (Pulse.at88 D t i) < slot D u (Pulse.sendAt D u 80 i 0) := by
  refine mma_across sw hw hi.le (List.getElem?_eq_some_iff.mp (Pulse.get88 hi.le)).1.le
    (advance_grad sw el hi) ?_
  change _ ≤ (mmaBook D u).baseAt i + Pulse.send D u 80 i 0
  apply Nat.add_le_add_left
  cases i with
  | zero =>
    simp only [Pulse.wait88,Pulse.initial88,Pulse.send,↓reduceIte]
    omega
  | succ i =>
    simp only [Pulse.wait88,Pulse.send,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,
      Load.Feed.usingTile,ite_eq_left (show i < work D u-1 by rw [← work_eq D sw.2.1]; omega),
      a1114,List.length_append,List.length_cons,List.length_nil]
    omega

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.score_free
#print axioms Lachesis.Backward.Main.Forward.grad_free
