import Kernels.FA4Backward.Main.IssuerExcludeBundle
import Kernels.FA4Backward.Main.IssuerRun

/-! # Handle exclusion along the even issuer's product path

This is the list between reading the handle and the closing protocol.
The induction needs no lower bound on the number of repeated turns.
All words used in waits and multicast signals avoid the handle bytes.
-/

namespace Lachesis.Backward.Main.Issuer
open Front Setup Handle Chunks Main.Bundle

set_option maxHeartbeats 850000
set_option maxRecDepth 12000

variable {S : Launches} {D : Setup S} {t : S.Thread} {i : Nat}

private theorem warm_basic (h : Active D t) : ∀ x ∈ warm D t, Basic D t x := by
  unfold warm
  repeat' refine append_basic ?_ ?_
  · exact cons_basic (waitAt_basic (by decide)) (cons_basic (waitAt_basic (by decide)) (one_basic Basic.fence))
  · exact a887_basic h
  · exact report_basic (by decide)
  · exact report_basic (by decide)
  · exact one_basic (waitAt_basic (by decide))
  · exact cons_basic (waitAt_basic (by decide)) (one_basic Basic.fence)
  · exact a960_basic h
  · exact report_basic (by decide)
  · exact cons_basic (waitAt_basic (by decide)) (one_basic Basic.fence)
  · exact a1026_basic h
  · exact report_basic (by decide)

private theorem a1114_basic (h : Active D t) : ∀ x ∈ a1114 D t i, Basic D t x := by
  unfold a1114 a1117
  repeat' refine append_basic ?_ ?_
  · exact one_basic (waitAt_basic (by decide))
  · exact one_basic (waitAt_basic (by decide))
  · exact one_basic Basic.fence
  · exact score_basic h (by decide) (by decide)
  · exact report_basic (by decide)
  · exact report_basic (by decide)
  · exact one_basic (waitAt_basic (by decide))
  · exact one_basic (waitAt_basic (by decide))
  · exact one_basic Basic.fence
  · exact aK_basic h
  · exact report_basic (by decide)

private theorem a1208_basic (h : Active D t) : ∀ x ∈ a1208 D t i, Basic D t x := by
  unfold a1208 a1210 a1280
  iterate 10 refine append_basic ?_ ?_
  · exact one_basic (waitAt_basic (by decide))
  · exact one_basic Basic.fence
  · exact score_basic h (by decide) (by decide)
  · exact report_basic (by decide)
  · exact one_basic (waitAt_basic (by decide))
  · exact one_basic (waitAt_basic (by decide))
  · exact one_basic Basic.fence
  · exact dq_basic h
  · exact dq_basic h
  · exact report_basic (by decide)
  · exact report_basic (by decide)

private theorem a1398_basic (h : Active D t) : ∀ x ∈ a1398 D t i, Basic D t x := by
  unfold a1398 a1404
  repeat' refine append_basic ?_ ?_
  · exact one_basic (waitAt_basic (by decide))
  · exact one_basic Basic.fence
  · exact kv_basic h (by decide)
  · exact report_basic (by decide)

private theorem a1446_basic (h : Active D t) : ∀ x ∈ a1446 D t i, Basic D t x := by
  unfold a1446 a1507
  iterate 15 refine append_basic ?_ ?_
  · exact report_basic (by decide)
  · exact one_basic (waitAt_basic (by decide))
  · exact one_basic (waitAt_basic (by decide))
  · exact one_basic Basic.fence
  · exact aK_basic h
  · exact report_basic (by decide)
  · exact report_basic (by decide)
  · exact one_basic (waitAt_basic (by decide))
  · exact one_basic (waitAt_basic (by decide))
  · exact one_basic (waitAt_basic (by decide))
  · exact one_basic Basic.fence
  · exact dq_basic h
  · exact dq_basic h
  · exact report_basic (by decide)
  · exact report_basic (by decide)
  · exact cons_basic (waitAt_basic (by decide)) (one_basic Basic.fence)

private theorem turns_basic (h : Active D t) {k : Nat} :
    ∀ a ∈ turns D t i k, Basic D t a := by
  intro a ha
  unfold turns at ha
  obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp ha
  suffices ∀ x ∈ turn D t j, Basic D t x from this a hit
  unfold turn
  exact append_basic (append_basic (a1114_basic h) (a1208_basic h)) (a1398_basic h)

theorem basic (h : Active D t) (_even : block t%2 = 0) (a : Act)
    (ha : a ∈ products D t) : Basic D t a := by
  suffices ∀ x ∈ products D t, Basic D t x from this a ha
  unfold products
  refine append_basic (warm_basic h) (cons_basic (waitAt_basic (by decide)) ?_)
  exact append_basic (turns_basic h) (a1446_basic h)

private theorem odd_basic {pc p : Nat} {r : Bool} (sep : p ∈ Init.offsets) :
    ∀ a ∈ Odd.report D t pc p i r, Basic D t a := by
  refine cons_basic (Basic.poll sep) (picked_basic (append_basic ?_ (one_basic (Basic.signal sep))))
  cases r
  · simp
  exact one_basic Basic.fence

theorem leg_basic (h : Active D t) : ∀ a ∈ leg D t, Basic D t a := by
  unfold leg
  split
  · exact basic h (by assumption)
  unfold Odd.program Odd.start Odd.endTile
  refine append_basic (append_basic (append_basic (append_basic ?_ ?_) ?_) ?_) ?_
  all_goals try exact odd_basic (by decide)
  intro a ha
  obtain ⟨i,_,atI⟩ := List.mem_flatMap.mp ha
  exact append_basic (append_basic (odd_basic (by decide)) (odd_basic (by decide)))
    (odd_basic (by decide)) a atI

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.basic
