import Kernels.FA4Backward.Main.LoadReadStatsPair

/-! # The initial loader interval -/

namespace Lachesis.Backward.Main.Load
open Front Setup

set_option maxHeartbeats 240000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}

private def startThrough4 (D : Setup S) (t : S.Thread) :=
  let a := firstTile D t
  [Act.broadcast 233 (block t%2)] ++
    (wait t 8 .cluster 1 :: expect D t 243 0 49152) ++
    tensor D t 248 .k a 0 ++
    tensor D t 271 .k a 1

private theorem label_startThrough4 (h : Active D t) (hw : warp t = 13) :
    Labeled D t ((loadBook D t).baseAt 0) (startThrough4 D t) := by
  have hi := h.tiles.1
  dsimp only [startThrough4]
  unfold Labeled
  refine Tagged.append ?_ ?site3
  refine Tagged.append ?_ ?site2
  refine Tagged.append ?_ ?site1
  refine Tagged.clear (Off.one Off.broadcast)
  case' site1 =>
    refine Tagged.cons (.inr (label_wait (x:=1) h hw .q hi.le (by decide) rfl ?_))
      ((label_arm (pc:=243) h hw .q hi (by simp) ?_))
  case' site2 =>
    refine label_tile (pc:=248) (f:=.k) (j:=0) h hw 0 hi (by decide) (fun elect => ?_)
  case' site3 =>
    refine label_tile (pc:=271) (f:=.k) (j:=1) h hw 0 hi (by decide) (fun elect => ?_)
  all_goals
    simp only [ite_self,
      (show ∀ x y : Nat, (if 2-block t%2+x = 0 then 0 else y) = y from
        fun x y => ite_eq_right (by omega)),
      List.length_append,List.length_cons,List.length_nil,Feed.nFull_eq,Feed.probeSlot,Feed.probeAt,
      ne_eq,not_false_eq_true,not_true_eq_false,and_true,true_and,and_false,false_and,
      Segment.tensor_width,Segment.stats_width,Segment.expect_width,Feed.sendAt,Feed.pollAt,Feed.pageStart,Feed.book,
      Feed.sectionNo,Feed.send,Feed.slot,Feed.loading,Feed.localWord,Feed.channel,
      Feed.tileNo,Feed.splitNo,copySeat,reduceCtorEq,Bool.false_eq_true,Nat.one_ne_zero,ite_eq_right hi.ne,↓reduceIte]
    try
      have we : Feed.pickWidth D t = 2 :=
        ite_eq_left (by assumption : lane t = leader D t)
      simp only [we]
    all_goals omega

private def startThrough8 (D : Setup S) (t : S.Thread) :=
  let a := firstTile D t
  startThrough4 D t ++
    tensor D t 296 .q a 0 ++
    tensor D t 319 .q a 1 ++
    (wait t 40 .cta 1 :: expect D t 345 32 512) ++
    stats D t 351 .log₂ a 214016 32

private theorem label_startThrough8 (h : Active D t) (hw : warp t = 13) :
    Labeled D t ((loadBook D t).baseAt 0) (startThrough8 D t) := by
  have hi := h.tiles.1
  dsimp only [startThrough8]
  unfold Labeled
  refine markedLog (x:=1) (n:=(loadBook D t).baseAt 0) (pc:=345) (pc':=351) h hw hi (firstTile D t) rfl rfl ?_ ?here6
  refine Tagged.append ?_ ?site5
  refine Tagged.append ?_ ?site4
  exact label_startThrough4 h hw
  case' site4 =>
    refine label_tile (pc:=296) (f:=.q) (j:=0) h hw 0 hi (by decide) (fun elect => ?_)
  case' site5 =>
    refine label_tile (pc:=319) (f:=.q) (j:=1) h hw 0 hi (by decide) (fun elect => ?_)
  all_goals
    simp only [startThrough4,
      ite_self,
      (show ∀ x y : Nat, (if 2-block t%2+x = 0 then 0 else y) = y from
        fun x y => ite_eq_right (by omega)),
      List.length_append,List.length_cons,List.length_nil,Feed.nFull_eq,Feed.probeSlot,Feed.probeAt,
      ne_eq,not_false_eq_true,not_true_eq_false,and_true,true_and,and_false,false_and,
      Segment.tensor_width,Segment.stats_width,Segment.expect_width,Feed.sendAt,Feed.pollAt,Feed.pageStart,Feed.book,
      Feed.sectionNo,Feed.send,Feed.slot,Feed.loading,Feed.localWord,Feed.channel,
      Feed.tileNo,Feed.splitNo,copySeat,reduceCtorEq,Bool.false_eq_true,Nat.one_ne_zero,ite_eq_right hi.ne,↓reduceIte]
    try
      have we : Feed.pickWidth D t = 2 :=
        ite_eq_left (by assumption : lane t = leader D t)
      simp only [we]
    omega

private def startThrough11 (D : Setup S) (t : S.Thread) :=
  let a := firstTile D t
  startThrough8 D t ++
    (wait t 24 .cluster 1 :: expect D t 366 16 65536) ++
    tensor D t 371 .v a 0 ++
    tensor D t 394 .v a 1

private theorem label_startThrough11 (h : Active D t) (hw : warp t = 13) :
    Labeled D t ((loadBook D t).baseAt 0) (startThrough11 D t) := by
  have hi := h.tiles.1
  dsimp only [startThrough11]
  unfold Labeled
  refine Tagged.append ?_ ?site10
  refine Tagged.append ?_ ?site9
  refine Tagged.append ?_ ?site8
  exact label_startThrough8 h hw
  case' site8 =>
    refine Tagged.cons (.inr (label_wait (x:=1) h hw .g hi.le (by decide) rfl ?_))
      ((label_arm (pc:=366) h hw .g hi (by simp) ?_))
  case' site9 =>
    refine label_tile (pc:=371) (f:=.v) (j:=0) h hw 0 hi (by decide) (fun elect => ?_)
  case' site10 =>
    refine label_tile (pc:=394) (f:=.v) (j:=1) h hw 0 hi (by decide) (fun elect => ?_)
  all_goals
    simp only [startThrough4,startThrough8,
      ite_self,
      (show ∀ x y : Nat, (if 2-block t%2+x = 0 then 0 else y) = y from
        fun x y => ite_eq_right (by omega)),
      List.length_append,List.length_cons,List.length_nil,Feed.nFull_eq,Feed.probeSlot,Feed.probeAt,
      ne_eq,not_false_eq_true,not_true_eq_false,and_true,true_and,and_false,false_and,
      Segment.tensor_width,Segment.stats_width,Segment.expect_width,Feed.sendAt,Feed.pollAt,Feed.pageStart,Feed.book,
      Feed.sectionNo,Feed.send,Feed.slot,Feed.loading,Feed.localWord,Feed.channel,
      Feed.tileNo,Feed.splitNo,copySeat,reduceCtorEq,Bool.false_eq_true,Nat.one_ne_zero,ite_eq_right hi.ne,↓reduceIte]
    try
      have we : Feed.pickWidth D t = 2 :=
        ite_eq_left (by assumption : lane t = leader D t)
      simp only [we]
    omega

private def startThrough14 (D : Setup S) (t : S.Thread) :=
  let a := firstTile D t
  startThrough11 D t ++
    tensor D t 417 .g a 0 ++
    tensor D t 440 .gt a 0 ++
    tensor D t 463 .gt a 1

private theorem label_startThrough14 (h : Active D t) (hw : warp t = 13) :
    Labeled D t ((loadBook D t).baseAt 0) (startThrough14 D t) := by
  have hi := h.tiles.1
  dsimp only [startThrough14]
  unfold Labeled
  refine Tagged.append ?_ ?site13
  refine Tagged.append ?_ ?site12
  refine Tagged.append ?_ ?site11
  exact label_startThrough11 h hw
  case' site11 =>
    refine label_tile (pc:=417) (f:=.g) (j:=0) h hw 0 hi (by decide) (fun elect => ?_)
  case' site12 =>
    refine label_tile (pc:=440) (f:=.gt) (j:=0) h hw 0 hi (by decide) (fun elect => ?_)
  case' site13 =>
    refine label_tile (pc:=463) (f:=.gt) (j:=1) h hw 0 hi (by decide) (fun elect => ?_)
  all_goals
    simp only [startThrough4,startThrough8,startThrough11,
      ite_self,
      (show ∀ x y : Nat, (if 2-block t%2+x = 0 then 0 else y) = y from
        fun x y => ite_eq_right (by omega)),
      List.length_append,List.length_cons,List.length_nil,Feed.nFull_eq,Feed.probeSlot,Feed.probeAt,
      ne_eq,not_false_eq_true,not_true_eq_false,and_true,true_and,and_false,false_and,
      Segment.tensor_width,Segment.stats_width,Segment.expect_width,Feed.sendAt,Feed.pollAt,Feed.pageStart,Feed.book,
      Feed.sectionNo,Feed.send,Feed.slot,Feed.loading,Feed.localWord,Feed.channel,
      Feed.tileNo,Feed.splitNo,copySeat,reduceCtorEq,Bool.false_eq_true,Nat.one_ne_zero,ite_eq_right hi.ne,↓reduceIte]

    have we : Feed.pickWidth D t = 2 :=
      ite_eq_left (by assumption : lane t = leader D t)
    simp only [we]
    omega

theorem label_start (h : Active D t) (hw : warp t = 13) :
    Labeled D t ((loadBook D t).baseAt 0) (start D t) := by
  have hi := h.tiles.1
  change Labeled D t _ (startThrough14 D t ++
    (wait t 56 .cta 1 :: expect D t 489 48 512) ++
    stats D t 495 .dot (firstTile D t) 214528 48 ++
    expect D t 508 320 32768 ++
    tensor D t 513 .kt (firstTile D t) 0)
  unfold Labeled
  refine Tagged.append ?_ ?site17
  refine Tagged.append ?_ ?site16
  refine markedDot (x:=1) (n:=(loadBook D t).baseAt 0) (pc:=489) (pc':=495) h hw hi (firstTile D t) rfl rfl ?_ ?here14
  exact label_startThrough14 h hw
  case' site16 =>
    refine label_arm (pc:=508) h hw .kt hi (by simp) ?_
  case' site17 =>
    refine label_tile (pc:=513) (f:=.kt) (j:=0) h hw 0 hi (by decide) (fun elect => ?_)
  all_goals
    simp only [startThrough4,startThrough8,startThrough11,startThrough14,
      ite_self,
      (show ∀ x y : Nat, (if 2-block t%2+x = 0 then 0 else y) = y from
        fun x y => ite_eq_right (by omega)),
      List.length_append,List.length_cons,List.length_nil,Feed.nFull_eq,Feed.probeSlot,Feed.probeAt,
      ne_eq,not_false_eq_true,not_true_eq_false,and_true,true_and,and_false,false_and,
      Segment.tensor_width,Segment.stats_width,Segment.expect_width,Feed.sendAt,Feed.pollAt,Feed.pageStart,Feed.book,
      Feed.sectionNo,Feed.send,Feed.slot,Feed.loading,Feed.localWord,Feed.channel,
      Feed.tileNo,Feed.splitNo,copySeat,reduceCtorEq,Bool.false_eq_true,Nat.one_ne_zero,ite_eq_right hi.ne,↓reduceIte]
    try
      have we : Feed.pickWidth D t = 2 :=
        ite_eq_left (by assumption : lane t = leader D t)
      simp only [we]
    omega

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.label_start
