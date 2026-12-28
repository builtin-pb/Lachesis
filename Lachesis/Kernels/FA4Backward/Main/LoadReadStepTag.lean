import Kernels.FA4Backward.Main.LoadReadStatsPair

/-! # All steady loader intervals -/

namespace Lachesis.Backward.Main.Load
open Front Setup

set_option maxHeartbeats 240000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}

private def stepThrough2 (D : Setup S) (t : S.Thread) (i : Nat) :=
  let a := firstTile D t+i
  (wait t 312 .cluster ((i+1)%2) :: wait t 304 .cluster ((i+1)%2) :: expect D t 572 304 16384) ++
    tensor D t 577 .qt a 0

private theorem label_stepThrough2 (h : Active D t) (hw : warp t = 13) (i : Nat) (hi : i+1 < work D t) :
    Labeled D t ((loadBook D t).baseAt (i+1)) (stepThrough2 D t i) := by
  have lo : i < work D t := by omega
  dsimp only [stepThrough2]
  unfold Labeled
  refine Tagged.append ?_ ?site1
  refine Tagged.cons (.inr (label_wait (x:=(i+1)%2) h hw .qt lo.le (by decide) (Feed.produce_parity i) ?_))
      ((Tagged.cons (.inr (label_probe (x:=(i+1)%2) h hw .qt (.inl ⟨rfl,lo⟩)
        (Feed.produce_parity i) ?_)) (label_arm (pc:=572) h hw .qt lo (by simp) ?_)))
  case' site1 =>
    refine label_tile (pc:=577) (f:=.qt) (j:=0) h hw i lo (by decide) (fun elect => ?_)
  all_goals
    simp only [ite_self,eq_self,
      (show ∀ x y : Nat, (if 2-block t%2+x = 0 then 0 else y) = y from
        fun x y => ite_eq_right (by omega)),
      List.length_append,List.length_cons,List.length_nil,Feed.nFull_eq,Feed.probeSlot,Feed.probeAt,
      ne_eq,not_false_eq_true,not_true_eq_false,and_true,true_and,and_false,false_and,
      Segment.tensor_width,Segment.stats_width,Segment.expect_width,Feed.sendAt,Feed.pollAt,Feed.pageStart,Feed.book,
      Feed.sectionNo,Feed.send,Feed.slot,Feed.loading,Feed.localWord,Feed.channel,
      Feed.tileNo,Feed.splitNo,copySeat,reduceCtorEq,Bool.false_eq_true,Nat.one_ne_zero,Nat.add_one_ne_zero,
      hi.ne,lo.ne,min_eq_left hi.le,↓reduceIte]
    try
      have we : Feed.pickWidth D t = 2 :=
        ite_eq_left (by assumption : lane t = leader D t)
      simp only [we]
    all_goals first | omega | (by_cases z : i = 0 <;> simp [z])

private def stepThrough5 (D : Setup S) (t : S.Thread) (i : Nat) :=
  let a := firstTile D t+i
  stepThrough2 D t i ++
    (wait t 8 .cluster (i%2) :: wait t 0 .cluster (i%2) :: expect D t 594 0 16384) ++
    tensor D t 600 .q (a+1) 0 ++
    tensor D t 612 .q (a+1) 1

private theorem label_stepThrough5 (h : Active D t) (hw : warp t = 13) (i : Nat) (hi : i+1 < work D t) :
    Labeled D t ((loadBook D t).baseAt (i+1)) (stepThrough5 D t i) := by
  have lo : i < work D t := by omega
  dsimp only [stepThrough5]
  unfold Labeled
  refine Tagged.append ?_ ?site4
  refine Tagged.append ?_ ?site3
  refine Tagged.append ?_ ?site2
  exact label_stepThrough2 h hw i hi
  case' site2 =>
    refine Tagged.cons (.inr (label_wait (x:=i%2) h hw .q hi.le (by decide) (Feed.consume_parity i) ?_))
      ((Tagged.cons (.inr (label_probe (x:=i%2) (i:=i+1) h hw .q (.inr ⟨.inl rfl,Nat.succ_pos _,hi.le⟩)
        (Feed.consume_parity i) ?_)) (label_arm (pc:=594) h hw .q hi (by simp) ?_)))
  case' site3 =>
    refine label_tile (pc:=600) (f:=.q) (j:=0) h hw (i+1) hi (by decide) (fun elect => ?_)
  case' site4 =>
    refine label_tile (pc:=612) (f:=.q) (j:=1) h hw (i+1) hi (by decide) (fun elect => ?_)
  all_goals
    simp only [stepThrough2,
      ite_self,
      (show ∀ x y : Nat, (if 2-block t%2+x = 0 then 0 else y) = y from
        fun x y => ite_eq_right (by omega)),
      List.length_append,List.length_cons,List.length_nil,Feed.nFull_eq,Feed.probeSlot,Feed.probeAt,
      ne_eq,not_false_eq_true,not_true_eq_false,and_true,true_and,and_false,false_and,
      Segment.tensor_width,Segment.stats_width,Segment.expect_width,Feed.sendAt,Feed.pollAt,Feed.pageStart,Feed.book,
      Feed.sectionNo,Feed.send,Feed.slot,Feed.loading,Feed.localWord,Feed.channel,
      Feed.tileNo,Feed.splitNo,copySeat,reduceCtorEq,Bool.false_eq_true,Nat.one_ne_zero,Nat.add_one_ne_zero,
      hi.ne,lo.ne,min_eq_left hi.le,↓reduceIte]
    try
      have we : Feed.pickWidth D t = 2 :=
        ite_eq_left (by assumption : lane t = leader D t)
      simp only [we]
    omega

private def stepThrough7 (D : Setup S) (t : S.Thread) (i : Nat) :=
  let a := firstTile D t+i
  stepThrough5 D t i ++
    (wait t 40 .cta (i%2) :: fixed ⟨[[.fence (.proxy (.sp .shared))]],[]⟩ :: expect D t 627 32 512) ++
    stats D t 632 .log₂ (a+1) 214016 32

private theorem label_stepThrough7 (h : Active D t) (hw : warp t = 13) (i : Nat) (hi : i+1 < work D t) :
    Labeled D t ((loadBook D t).baseAt (i+1)) (stepThrough7 D t i) := by
  have lo : i < work D t := by omega
  dsimp only [stepThrough7]
  refine markedLog (x:=i%2) (pc:=627) (pc':=632) h hw hi (firstTile D t+i+1) rfl (Feed.consume_parity i)
    (label_stepThrough5 h hw i hi) ?_
  simp only [stepThrough2,stepThrough5,
    List.length_append,List.length_cons,Feed.nFull_eq,Feed.probeSlot,Feed.probeAt,
      ne_eq,not_false_eq_true,not_true_eq_false,and_true,true_and,and_false,false_and,Segment.tensor_width,Segment.stats_width,
    Segment.expect_width,Feed.pollAt,Feed.pageStart,Feed.book,Feed.sectionNo,Feed.slot,
    Feed.loading,reduceCtorEq,hi.ne,Nat.add_one_ne_zero,↓reduceIte]
  omega

private def stepThrough11 (D : Setup S) (t : S.Thread) (i : Nat) :=
  let a := firstTile D t+i
  stepThrough7 D t i ++
    (wait t 24 .cluster (i%2) :: wait t 16 .cluster (i%2) :: expect D t 645 16 32768) ++
    tensor D t 650 .g (a+1) 0 ++
    tensor D t 662 .gt (a+1) 0 ++
    tensor D t 674 .gt (a+1) 1

private theorem label_stepThrough11 (h : Active D t) (hw : warp t = 13) (i : Nat) (hi : i+1 < work D t) :
    Labeled D t ((loadBook D t).baseAt (i+1)) (stepThrough11 D t i) := by
  have lo : i < work D t := by omega
  dsimp only [stepThrough11]
  unfold Labeled
  refine Tagged.append ?_ ?site10
  refine Tagged.append ?_ ?site9
  refine Tagged.append ?_ ?site8
  refine Tagged.append ?_ ?site7
  exact label_stepThrough7 h hw i hi
  case' site7 =>
    refine Tagged.cons (.inr (label_wait (x:=i%2) h hw .g hi.le (by decide) (Feed.consume_parity i) ?_))
      ((Tagged.cons (.inr (label_probe (x:=i%2) (i:=i+1) h hw .g (.inr ⟨.inr rfl,Nat.succ_pos _,hi.le⟩)
        (Feed.consume_parity i) ?_)) (label_arm (pc:=645) h hw .g hi (by simp) ?_)))
  case' site8 =>
    refine label_tile (pc:=650) (f:=.g) (j:=0) h hw (i+1) hi (by decide) (fun elect => ?_)
  case' site9 =>
    refine label_tile (pc:=662) (f:=.gt) (j:=0) h hw (i+1) hi (by decide) (fun elect => ?_)
  case' site10 =>
    refine label_tile (pc:=674) (f:=.gt) (j:=1) h hw (i+1) hi (by decide) (fun elect => ?_)
  all_goals
    simp only [stepThrough2,stepThrough5,stepThrough7,
      ite_self,
      (show ∀ x y : Nat, (if 2-block t%2+x = 0 then 0 else y) = y from
        fun x y => ite_eq_right (by omega)),
      List.length_append,List.length_cons,List.length_nil,Feed.nFull_eq,Feed.probeSlot,Feed.probeAt,
      ne_eq,not_false_eq_true,not_true_eq_false,and_true,true_and,and_false,false_and,
      Segment.tensor_width,Segment.stats_width,Segment.expect_width,Feed.sendAt,Feed.pollAt,Feed.pageStart,Feed.book,
      Feed.sectionNo,Feed.send,Feed.slot,Feed.loading,Feed.localWord,Feed.channel,
      Feed.tileNo,Feed.splitNo,copySeat,reduceCtorEq,Bool.false_eq_true,Nat.one_ne_zero,Nat.add_one_ne_zero,
      hi.ne,lo.ne,min_eq_left hi.le,↓reduceIte]
    try
      have we : Feed.pickWidth D t = 2 :=
        ite_eq_left (by assumption : lane t = leader D t)
      simp only [we]
    omega

theorem label_step (h : Active D t) (hw : warp t = 13) (i : Nat) (hi : i+1 < work D t) :
    Labeled D t ((loadBook D t).baseAt (i+1)) (step D t i) := by
  have lo : i < work D t := by omega
  change Labeled D t _ (stepThrough11 D t i ++
    (wait t 56 .cta (i%2) :: fixed ⟨[[.fence (.proxy (.sp .shared))]],[]⟩ :: expect D t 689 48 512) ++
    stats D t 694 .dot (firstTile D t+i+1) 214528 48)
  refine markedDot (x:=i%2) (pc:=689) (pc':=694) h hw hi (firstTile D t+i+1) rfl (Feed.consume_parity i)
    (label_stepThrough11 h hw i hi) ?_
  simp only [stepThrough2,stepThrough5,stepThrough7,stepThrough11,
    List.length_append,List.length_cons,Feed.nFull_eq,Feed.probeSlot,Feed.probeAt,
      ne_eq,not_false_eq_true,not_true_eq_false,and_true,true_and,and_false,false_and,Segment.tensor_width,Segment.stats_width,
    Segment.expect_width,Feed.pollAt,Feed.pageStart,Feed.book,Feed.sectionNo,Feed.slot,
    Feed.loading,reduceCtorEq,hi.ne,Nat.add_one_ne_zero,↓reduceIte]
  omega

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.label_step
