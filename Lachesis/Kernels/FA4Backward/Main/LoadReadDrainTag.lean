import Kernels.FA4Backward.Main.LoadReadMark

/-! # The terminal loader interval -/

namespace Lachesis.Backward.Main.Load
open Front Setup

set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}

theorem label_drain (h : Active D t) (hw : warp t = 13) (i : Nat) (last : i+1 = work D t) :
    Labeled D t ((loadBook D t).baseAt (i+1)) (drain D t i) := by
  have lo : i < work D t := by omega
  have eq : D.c.tiles-1 = firstTile D t+i := by unfold work at last; omega
  rw [drain,waits,eq,wake]
  refine Tagged.append (Tagged.append (Tagged.append
    (Tagged.cons (.inr (label_wait (x:=(i+1)%2) h hw .qt lo.le (by decide) (Feed.produce_parity i) ?_))
      (Tagged.cons (.inr (label_probe (x:=(i+1)%2) h hw .qt (.inl ⟨rfl,lo⟩)
        (Feed.produce_parity i) ?_)) (label_arm (pc:=714) h hw .qt lo (by simp) ?_)))
    (label_tile (pc:=719) (f:=.qt) (j:=0) h hw i lo (by decide) ?_))
    (Tagged.cons (.inr (label_probe (x:=i%2) (i:=i+1) h hw .q (.inr ⟨.inl rfl,Nat.succ_pos _,last.le⟩)
      (Feed.consume_parity i) ?_))
      (Tagged.cons (.inr (label_probe (x:=i%2) (i:=i+1) h hw .g (.inr ⟨.inr rfl,Nat.succ_pos _,last.le⟩)
        (Feed.consume_parity i) ?_))
        (Tagged.clear (Off.chosen (Off.one (Off.signal (p:=328) (by decide))))))))
    (Tagged.cons (.inr (label_wait (x:=i%2) h hw .q last.le (by decide) (Feed.consume_parity i) ?_))
      (Tagged.cons (.inr (label_wait (x:=i%2) h hw .log last.le (by decide) (Feed.consume_parity i) ?_))
        (Tagged.cons (.inr (label_wait (x:=(i+2)%2) h hw .qt last.le (by decide) (Feed.produce_parity (i+1)) ?_))
          (Tagged.cons (.inr (label_wait (x:=i%2) h hw .g last.le (by decide) (Feed.consume_parity i) ?_))
            (Tagged.one (label_wait (x:=i%2) h hw .dot last.le (by decide) (Feed.consume_parity i) ?_))))))
  all_goals
    try intro elect
  all_goals
    simp only [List.length_append,List.length_cons,Feed.nFull_eq,Feed.probeSlot,Feed.probeAt,
      ne_eq,not_false_eq_true,not_true_eq_false,and_true,true_and,and_false,false_and,
      expect,tensor,Feed.pick_width,Feed.sendAt,Feed.pollAt,Feed.pageStart,Feed.book,
      Feed.sectionNo,Feed.send,Feed.slot,Feed.loading,Feed.localWord,Feed.channel,Feed.tileNo,
      copySeat,Feed.splitNo,eq_self,reduceCtorEq,Bool.false_eq_true,← last,
      ite_eq_right (show i ≠ i+1 by omega), ite_self, ite_eq_right (show 2-block t%2+0 ≠ 0 by omega),min_self,min_eq_right (Nat.le_succ (i+1)),↓reduceIte]
    try
      have we : Feed.pickWidth D t = 2 :=
        ite_eq_left (by assumption : lane t = leader D t)
      rw [we]
    all_goals first | omega | (by_cases z : i = 0 <;> simp [z])

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.label_drain
