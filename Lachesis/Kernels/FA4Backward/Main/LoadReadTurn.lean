import Kernels.FA4Backward.Main.LoadReadWarm

/-! # Regular product turns consume Q/G of i+1 and Qᵗ of i -/

namespace Lachesis.Backward.Main.Load
open Front Setup Main.Bundle Main.Issuer

set_option maxHeartbeats 1200000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread} {i : Nat}

private theorem first_group (h : Active D t) (hw : warp t = 12) (even : block t%2 = 0)
    (hi : i+1 < work D t) :
    Labeled D t ((mmaBook D t).baseAt (i+1)) (a1114 D t i) := by
  have lo : i < work D t := by omega
  have mid : i < work D t-1 := by omega
  unfold a1114
  refine Tagged.append ?_ (label_back (pc:=1100) h hw even .qt rfl (by decide) lo (fun chosen => ?_))
  refine Tagged.append ?_ (Tagged.clear Off.key)
  refine Tagged.append ?_ (Tagged.clear (Off.one .fence))
  refine Tagged.append ?_ (Tagged.clear (Off.one (Off.waitAt (p:=88) (by decide))))
  refine Tagged.append ?_ (Tagged.one (label_ask h hw even .qt rfl lo (by simp) ?_))
  refine Tagged.append ?_ (label_back (pc:=1057) h hw even .q rfl (by decide) hi (fun chosen => ?_))
  refine Tagged.append ?_ (Tagged.clear (Off.reports (p:=64) (by decide)))
  refine Tagged.append ?_ (Tagged.clear Off.score)
  refine Tagged.append ?_ (Tagged.clear (Off.one .fence))
  refine Tagged.append ?_ (Tagged.clear (Off.one (Off.waitAt (p:=152) (by decide))))
  refine Tagged.one (label_ask h hw even .q rfl hi (by simp) ?_)
  all_goals
    simp only [Feed.sendAt,Feed.send,Feed.sendBack,Feed.sendQ,Feed.pollAt,Feed.pageStart,Feed.sectionNo,Feed.book,Feed.slot,
      Feed.localWord,even,or_true,Feed.usingTile,reduceCtorEq,Bool.false_eq_true,
      ↓reduceIte,min_eq_left hi.le,mid,List.length_append,List.length_cons,List.length_nil,
      Nat.add_one_ne_zero,Nat.add_sub_cancel,a1114]
    try
      have e : (report D t 1100 312).length = 2 :=
        (Feed.pick_width ..).trans (ite_eq_left (by assumption : lane t = leader D t))
      rw [e]
    all_goals omega

private theorem second_group (h : Active D t) (hw : warp t = 12) (even : block t%2 = 0)
    (hi : i+1 < work D t) :
    Labeled D t ((mmaBook D t).baseAt (i+1)+(a1114 D t i).length) (a1208 D t i) := by
  have lo : i < work D t := by omega
  have mid : i < work D t-1 := by omega
  unfold a1208
  refine Tagged.append ?_ (Tagged.clear (Off.reports (p:=336) (by decide)))
  refine Tagged.append ?_ (Tagged.clear (Off.reports (p:=144) (by decide)))
  refine Tagged.append ?_ (Tagged.clear Off.dq)
  refine Tagged.append ?_ (Tagged.clear Off.dq)
  refine Tagged.append ?_ (Tagged.clear (Off.one .fence))
  refine Tagged.append ?_ (Tagged.clear (Off.one (Off.waitAt (p:=352) (by decide))))
  refine Tagged.append ?_ (Tagged.clear (Off.one (Off.waitAt (p:=96) (by decide))))
  refine Tagged.append ?_ (Tagged.clear (Off.reports (p:=80) (by decide)))
  refine Tagged.append ?_ (Tagged.clear Off.score)
  refine Tagged.append ?_ (Tagged.clear (Off.one .fence))
  refine Tagged.one (label_ask h hw even .g rfl hi (by simp) ?_)
  all_goals
    simp only [Feed.sendAt,Feed.pollAt,Feed.pageStart,Feed.sectionNo,Feed.book,Feed.slot,
      Feed.localWord,even,or_true,Feed.send,Feed.sendBack,Feed.usingTile,Feed.sendQ,reduceCtorEq,
      Bool.false_eq_true,Nat.add_one_ne_zero,Nat.add_sub_cancel,↓reduceIte,
      min_eq_left hi.le,mid,List.length_append,List.length_cons,List.length_nil]
    <;> omega

theorem label_turn (h : Active D t) (hw : warp t = 12) (even : block t%2 = 0)
    (hi : i+1 < work D t) :
    Labeled D t ((mmaBook D t).baseAt (i+1)) (Issuer.turn D t i) := by
  unfold Issuer.turn a1398
  refine Tagged.append (Tagged.append (first_group h hw even hi) (second_group h hw even hi)) ?_
  refine Tagged.append ?_ (label_back (pc:=1322) h hw even .g rfl (by decide) hi ?_)
  refine Tagged.append ?_ (Tagged.clear Off.kv)
  refine Tagged.append (Tagged.clear (Off.one (Off.waitAt (p:=72) (by decide))))
      (Tagged.clear (Off.one .fence))
  intro chosen
  have e : (report D t 1322 24).length = 2 := (Feed.pick_width ..).trans (ite_eq_left chosen)
  simp only [Feed.sendAt,Feed.pageStart,Feed.sectionNo,Feed.book,
    Feed.localWord,even,or_true,Feed.send,Feed.sendBack,reduceCtorEq,
    Bool.false_eq_true,Nat.add_one_ne_zero,Nat.add_sub_cancel,↓reduceIte,
    Issuer.turn,a1398,List.length_append,e]
  omega

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.label_turn
