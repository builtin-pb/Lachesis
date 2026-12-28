import Kernels.FA4Backward.Main.ForwardBlock
import Kernels.FA4Backward.Main.LoadReadUnits
import Kernels.FA4Backward.Main.PortRole

/-! # Only the handover uses the parity word at 296 in the issuer

A parity test in the issuer body may recur in any number of turns.
None of those tests is the terminal wait, whose sense happens to
coincide with several of them. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

variable {S : Launches} {t : S.Thread} {D : Setup S} {a : Act}
    {i m : Nat} {u : Told}

open Main.Issuer Main.Bundle in
theorem spare (D : Setup S) (t : S.Thread) :
    ∀ a ∈ products D t, Off [296] t a := by
  have body : ∀ a ∈ turns D t 0 (more D t), Off [296] t a := by
    intro a ha
    unfold turns at ha
    obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp ha
    suffices ∀ a ∈ turn D t i, Off [296] t a from this a hit
    unfold turn a1114 a1208 a1398
    repeat' first
      | exact Off.key
      | exact Off.kv
      | exact Off.score
      | exact Off.dq
      | refine Off.append ?_ ?_
      | exact Off.reports (by decide)
      | exact Off.one (Off.waitAt (by decide))
      | exact Off.one Off.fence
  unfold products warm a1446
  repeat' first
    | exact body
    | exact Off.key
    | exact Off.value
    | exact Off.score0
    | exact Off.score1
    | exact Off.dq
    | refine Off.append ?_ ?_
    | exact Off.reports (by decide)
    | exact Off.one (Off.waitAt (by decide))
    | exact Off.one Off.fence
    | refine Off.cons (Off.waitAt (by decide)) ?_

private theorem odd_report {pc p i : Nat} (no : p ≠ 296) (b : Bool) :
    ∀ a ∈ Issuer.Odd.report D t pc p i b, Off [296] t a := by
  refine Off.cons (.poll (by simp [no])) (Off.chosen (Off.append ?_ (Off.one (.signal (by simp [no])))))
  cases b
  · simp
  exact Off.one .fence

private theorem leg_spare (D : Setup S) (t : S.Thread) :
    ∀ a ∈ Issuer.leg D t, Off [296] t a := by
  unfold Issuer.leg
  split
  · exact spare D t
  unfold Issuer.Odd.program Issuer.Odd.start Issuer.Odd.endTile
  refine Off.append (Off.append (Off.append (Off.append ?_ ?_) ?_) ?_) ?_
  all_goals try exact odd_report (by decide) _
  intro a ha
  obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp ha
  suffices ∀ a ∈ Issuer.Odd.step D t i, Off [296] t a from this a hit
  refine Off.append (Off.append ?_ ?_) ?_
  all_goals exact odd_report (by decide) _

theorem disjoint (loc : a ∈ Issuer.leg D t) :
    ¬ shape t a m (pollRecord (sharedBytes (block t) 296 8) .cluster false u) := by
  intro sh
  have good := (Port.off (leg_spare D t a loc) sh).1 _ (.head _) _ (.head _)
  change ∃ c q, q ∉ [296] ∧ sharedBytes (block t) 296 8 = sharedBytes c q 8 at good
  obtain ⟨c,q,free,eq⟩ := good
  exact free ((Port.same eq).2 ▸ List.mem_singleton_self 296)

open private issuer from Kernels.FA4Backward.Main.ForwardClose in
theorem no_tail (hw : warp t = 12) (lo : atTake D t+3 ≤ i) (hi : i < atStop D t)
    (ha : (actions D t)[i]? = some a) :
    ¬ shape t a m (pollRecord (sharedBytes (block t) 296 8) .cluster false u) := by
  let f := ((prologue D t ++ [firstAction t]) ++ Issuer.start t)
  have first : f.length = atTake D t + 3 := by
    simp only [f,atTake,List.length_append,List.length_singleton]
    rfl
  have bound : i < (f ++ Issuer.leg D t).length := by
    rw [List.length_append,first]; exact hi
  rw [issuer D hw,List.getElem?_append_left bound,List.getElem?_append_right
    (show f.length ≤ i by omega)] at ha
  exact disjoint (List.mem_of_getElem? ha)

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.no_tail
