import Kernels.FA4Backward.Main.LoadReadOddTag
import Kernels.FA4Backward.Main.LoadReadTurn
import Kernels.FA4Backward.Main.LoadReadLast

/-! # Product loop census -/

namespace Lachesis.Backward.Main.Load
open Front Setup Script

set_option maxHeartbeats 1100000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}

private theorem products_tag (h : Active D t) (hw : warp t = 12) (even : block t%2 = 0) :
    Labeled D t ((lead D t).length+(Issuer.start t).length) (Issuer.products D t) := by
  have positive := h.tiles.1
  have through :
      Labeled D t (mmaBook D t).pre.length ((mmaBook D t).page (work D t-1+2)) := by
    refine Tagged.loop (b:=mmaBook D t) ?_
    rintro (_|i) hi
    · exact label_warm h hw even
    dsimp only [mmaBook,Book.sandwich]
    by_cases mid : i < work D t-1
    · rw [if_pos mid]
      exact label_turn h hw even (show i+1 < work D t by omega)
    rw [if_neg mid]
    have eq : i = work D t-1 := by omega
    subst i
    exact label_last h hw even (show work D t-1+1 = work D t by omega)
  simpa only [mmaBook,Book.page,Book.span,Issuer.products,Issuer.turns,Issuer.more,
    List.length_append,List.append_assoc,List.cons_append,List.nil_append] using through

theorem issuer_tag (h : Active D t) (hw : warp t = 12) :
    Labeled D t (lead D t).length (Issuer.program D t) := by
  unfold Issuer.program
  refine Tagged.append ?_ (Tagged.clear (Off.one .exit))
  refine Tagged.append ?_ (Tagged.clear (Off.cons .relinquish (Off.cons .bar
    (Off.cons .fence (Off.cons .fence (Off.cons .broadcast (Off.cons (.signal (p:=296) (by decide))
      (Off.cons (.poll (p:=296) (by decide)) (Off.cons .fence (Off.one .dealloc))))))))))
  refine Tagged.append (Tagged.clear (Off.cons .alloc (Off.cons .bar (Off.one .handle)))) ?_
  unfold Issuer.leg
  split
  · exact products_tag h hw (by assumption)
  exact odd_tag h hw (by assumption)

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.issuer_tag
