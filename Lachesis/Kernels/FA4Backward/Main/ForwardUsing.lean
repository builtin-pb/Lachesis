import Kernels.FA4Backward.Main.ForwardLoading

/-! # Return credits follow a warp instruction

In the two statistic paths it is a tensor load. For the MMA issuer
use the first broadcast or election after each ready test. Count only
through this witness, leaving the longer product suffix abstract. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load Main.Bundle

set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {i j c k : Nat} {z : Load.Feed}

open Compute in
open private Compute.entry_points Compute.read_points Compute.prior_points Compute.prob_points
  Compute.notify_points from Kernels.FA4Backward.Main.ComputeAgreeTurn in
private theorem statistic (D : Setup S) (sw : SameWarp t u)
    (loc : z.localWord = true) (i k : Nat) :
    meter (Compute.iteration D t i) (z.slot false D t i) <
      meter (Compute.iteration D u i) (z.send false D u i k) := by
  have stats : z = .log ∨ z = .dot := by cases z <;> simp_all [Load.Feed.localWord]
  rcases stats with rfl | rfl
  · apply lt_of_lt_of_le _ (meter_mono _ (show 4 ≤ Load.Feed.log.send false D u i k from ?_))
    · exact Nat.lt_succ_self _
    simp only [Load.Feed.send,Load.Feed.sendBack,Bool.false_eq_true,↓reduceIte,
      probabilities,List.length_append,a1723,a1735,List.length_cons,List.length_nil]
    omega
  let next := (probabilities D u i).length + 4
  have le : next ≤ Load.Feed.dot.send false D u i k := by
    simp only [next,Load.Feed.send,Load.Feed.sendBack,Bool.false_eq_true,↓reduceIte,
      lowActs,List.length_append,a2375,a2392,List.length_cons,List.length_nil]
    omega
  apply lt_of_lt_of_le _ (meter_mono _ le)
  have eq : ((probabilities D t i).filterMap point).length =
      ((probabilities D u i).filterMap point).length := by
    simp only [probabilities,List.filterMap_append,Compute.entry_points,Compute.read_points,
      Compute.prior_points,Compute.prob_points,Compute.notify_points,Reduce.address,readCol,writeCol,
      Final.group,sw.2.2]
  simp only [Compute.iteration,List.append_assoc,Load.Feed.slot,Load.Feed.localWord,true_or,Load.Feed.usingTile,
    Bool.false_eq_true,↓reduceIte,next]
  rw [split_meter]
  unfold meter
  rw [List.take_left,eq]
  exact Nat.lt_succ_self _

open Issuer (warm report turn a1114 a1208 a1398 a1446 waitAt)

private def stepCount (i : Nat) : Load.Feed → Nat
  | .g => if i = 0 then 4 else 3
  | _ => 4

private theorem issued (D : Setup S) (u : S.Thread) (i k : Nat)
    (loc : z.localWord = false) (kt : z ≠ .kt) :
    z.usingTile D u i + stepCount i z ≤ z.send false D u i k := by
  cases z <;> try contradiction <;> simp only [Load.Feed.localWord] at loc <;> try contradiction
  all_goals
    cases i <;> simp only [Load.Feed.send,Load.Feed.sendBack,Load.Feed.usingTile,
      Bool.false_eq_true,↓reduceIte,Load.Feed.sendQ,stepCount,Nat.add_sub_cancel,
      Nat.succ_ne_zero,warm,turn,a1114,a1208,a1398,List.length_append,List.length_cons,List.length_nil,
      a887,aK,a960,a1026,report,picked]
  all_goals try split_ifs
  all_goals omega


theorem interval_keys (D : Setup S) (t u : S.Thread) (i : Nat) :
    (a1114 D t i).filterMap point = (a1114 D u i).filterMap point := by
  simp only [a1114,waitAt,Issuer.after,a1117,aK,Chunks.score,Chunks.kv,
    report,picked,List.filterMap_append,gate_points,List.filterMap_cons,
    List.filterMap_nil,eight_points,Act.poll,Act.commitBoth,fixed,elect,together]
  simp only [point,ite_self]

private theorem middle_use (D : Setup S) (t u : S.Thread) (i : Nat)
    (loc : z.localWord = false) (kt : z ≠ .kt) (qt : z ≠ .qt) :
    meter (turn D t i) (z.usingTile D t (i+1)) <
      meter (turn D u i) (z.usingTile D u (i+1) + stepCount (i+1) z) := by
  have tag : z = .q ∨ z = .g := by cases z <;> simp_all [Load.Feed.localWord]
  rcases tag with rfl|rfl
  · exact Nat.zero_lt_one
  change meter _ (a1114 D t i).length < meter _ ((a1114 D u i).length+3)
  unfold turn
  rw [List.append_assoc,List.append_assoc (a1114 D u i),split_meter]
  unfold meter
  rw [List.take_left,interval_keys D t u]
  exact Nat.lt_succ_self _

private theorem warm_use (D : Setup S) (t u : S.Thread)
    (loc : z.localWord = false) (kt : z ≠ .kt) (qt : z ≠ .qt) :
    meter (warm D t ++ [waitAt t 320 0]) (z.usingTile D t 0) <
      meter (warm D u ++ [waitAt u 320 0]) (z.usingTile D u 0 + stepCount 0 z) := by
  have tag : z = .q ∨ z = .g := by cases z <;> simp_all [Load.Feed.localWord]
  rcases tag with rfl|rfl
  · exact Nat.zero_lt_one
  simp only [Load.Feed.usingTile,↓reduceIte,stepCount,Bool.false_eq_true,warm]
  apply Gap.lt
  iterate 5 apply Gap.late
  rw [List.append_assoc _ _ (a960 D t),List.append_assoc _ _ (a960 D u)]
  rw [List.append_assoc _ _ (_ ++ a960 D t),List.append_assoc _ _ (_ ++ a960 D u)]
  refine Gap.head ?_ ?_ ?_ ?_ Nat.zero_lt_one
  · simp <;> omega
  · simp <;> omega
  · simp only [a887,Chunks.score,report,picked,List.filterMap_append,gate_points,
      List.filterMap_cons,List.filterMap_nil,eight_points,Act.commitBoth,elect,together,
      waitAt,Act.poll,Issuer.after,fixed]
    simp only [point,ite_self]
  simp only [a960,List.length_append,List.length_cons,List.length_nil]
  omega

theorem split4 {x y : List Act} {a b c : Act} :
    x ++ [a] ++ [b] ++ [c] ++ y = x ++ ([a] ++ ([b] ++ ([c] ++ y))) := by
  simp only [List.append_assoc]

private theorem transpose_use (sw : SameWarp t u) (live : i < work D u)
    :
    meter ((mmaBook D t).turn (Load.Feed.qt.sectionNo (work D t) i))
        (Load.Feed.qt.usingTile D t i) <
      meter ((mmaBook D u).turn (Load.Feed.qt.sectionNo (work D u) i))
        (Load.Feed.qt.usingTile D u i + 4) := by
  simp only [mmaBook,Load.Feed.sectionNo,work_eq D sw.2.1,
    min_eq_left (show i+1 ≤ work D u from live),Book.sandwich,
    Load.Feed.usingTile,Bool.false_eq_true,↓reduceIte]
  apply Gap.lt
  split
  · unfold turn a1114
    iterate 3 apply Gap.late
    rw [split4 (y:=aK D t _ _),split4 (y:=aK D u _ _)]
    refine Gap.head ?_ ?_ ?_ ?_ Nat.zero_lt_one
    · simp <;> omega
    · simp <;> omega
    · simp only [a1117,Chunks.score,report,picked,List.filterMap_append,gate_points,
        List.filterMap_cons,List.filterMap_nil,eight_points,Act.commitBoth,elect,together,
        waitAt,Act.poll,Issuer.after,fixed]
      simp only [point,ite_self]
    simp only [aK,List.length_append,List.length_cons,List.length_nil]
    omega
  unfold a1446
  iterate 11 apply Gap.late
  rw [split4 (y:=aK D t _ _),split4 (y:=aK D u _ _)]
  refine Gap.head rfl rfl ?_ ?_ Nat.zero_lt_one
  · simp only [report,picked,gate_points,List.filterMap_cons,
      List.filterMap_nil,Act.commitBoth,elect,together]
    simp only [point,ite_self]
  simp only [aK,List.length_append,List.length_cons,List.length_nil]
  omega

theorem using_tile (sw : SameWarp t u) (tick : z.Ticket false D u c i k) :
    meter ((z.book false D t).turn (z.sectionNo (work D t) i)) (z.slot false D t i) <
      meter ((z.book false D u).turn (z.sectionNo (work D u) i)) (z.send false D u i k) := by
  have live := tick.turn
  have kt : z ≠ .kt := fun bad => Bool.noConfusion (tick.kt bad).1
  cases loc : z.localWord with
  | true =>
    have q : z ≠ .qt := by rintro rfl; cases loc
    simp only [Load.Feed.book,Load.Feed.sectionNo,ite_eq_right q,loc,statBook,
      Bool.false_eq_true,↓reduceIte]
    exact statistic D sw loc i k
  | false =>
    have even : block u%2 = 0 := by
      have eq := tick.blockEq
      simp [Load.Feed.fromBlock,loc] at eq
      omega
    simp only [Load.Feed.book,Load.Feed.slot,loc,Bool.false_eq_true,↓reduceIte,sw.2.1,even,or_true]
    apply lt_of_lt_of_le _ (meter_mono _ (issued D u i k loc kt))
    by_cases qt : z = .qt
    · subst z
      exact transpose_use sw live
    simp only [mmaBook,Load.Feed.sectionNo,ite_eq_right qt,work_eq D sw.2.1]
    cases i with
    | zero => exact warm_use D t u loc kt qt
    | succ i =>
      simp only [Book.sandwich,ite_eq_left (show i < work D u-1 from by omega)]
      exact middle_use D t u i loc kt qt

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.using_tile
