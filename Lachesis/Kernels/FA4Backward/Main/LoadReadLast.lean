import Kernels.FA4Backward.Main.LoadReadWarm

/-! # The product drain consumes only Qᵗ -/

namespace Lachesis.Backward.Main.Load
open Front Setup Main.Bundle Main.Issuer

set_option maxHeartbeats 1200000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread} {i : Nat}

theorem label_last (h : Active D t) (hw : warp t = 12) (even : block t%2 = 0)
    (hi : i+1 = work D t) :
    Labeled D t ((mmaBook D t).baseAt (i+1)) (a1446 D t i) := by
  have lo : i < work D t := by omega
  have stop : ¬ i < work D t-1 := by omega
  unfold a1446
  refine Tagged.append ?_ (Tagged.clear (Off.cons (Off.waitAt (p:=152) (by decide)) (Off.one .fence)))
  refine Tagged.append ?_ (Tagged.clear (Off.reports (p:=336) (by decide)))
  refine Tagged.append ?_ (Tagged.clear (Off.reports (p:=144) (by decide)))
  refine Tagged.append ?_ (Tagged.clear Off.dq)
  refine Tagged.append ?_ (Tagged.clear Off.dq)
  refine Tagged.append ?_ (Tagged.clear (Off.one .fence))
  refine Tagged.append ?_ (Tagged.clear (Off.one (Off.waitAt (p:=152) (by decide))))
  refine Tagged.append ?_ (Tagged.clear (Off.one (Off.waitAt (p:=352) (by decide))))
  refine Tagged.append ?_ (Tagged.clear (Off.one (Off.waitAt (p:=96) (by decide))))
  refine Tagged.append ?_ (Tagged.clear (Off.reports (p:=120) (by decide)))
  refine Tagged.append ?_ (label_back (pc:=1376) h hw even .qt rfl (by decide) lo (fun _ => ?_))
  refine Tagged.append ?_ (Tagged.clear Off.key)
  refine Tagged.append ?_ (Tagged.clear (Off.one .fence))
  refine Tagged.append ?_ (Tagged.clear (Off.one (Off.waitAt (p:=88) (by decide))))
  refine Tagged.append (Tagged.clear (Off.reports (p:=112) (by decide)))
    (Tagged.one (label_ask h hw even .qt rfl lo (by simp) ?_))
  all_goals
    simp only [Feed.sendAt,Feed.pollAt,Feed.pageStart,Feed.sectionNo,Feed.book,Feed.slot,
      Feed.localWord,even,or_true,Feed.send,Feed.sendBack,Feed.usingTile,reduceCtorEq,
      Bool.false_eq_true,ite_eq_right stop,min_eq_left hi.le,↓reduceIte,
      List.length_append,List.length_cons,List.length_nil] <;> omega

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.label_last
