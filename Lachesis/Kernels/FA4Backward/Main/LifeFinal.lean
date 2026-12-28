import Kernels.FA4Backward.Main.LifeOpen
import Kernels.FA4Backward.Main.ForwardSectors
import Kernels.FA4Backward.Main.ComputeValueAckQ

/-! # The terminal multicast of +336

Use the drain's final commit for the lifetime of remote reads and
tensor writes. Each product also has its own earlier publication
for dataflow. -/

namespace Lachesis.Backward.Main.Life
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}


open Issuer Forward
variable {op : AsyncOp} {rec : Record} {b : Act}

theorem final_position (h : Active D t) (hw : Pulse.issuing t) :
    Pulse.sendAt D t 336 (work D t-1) 0 + 3 = atStop D t := by
  let b := Load.mmaBook D t
  have num := h.tiles.1
  have span : b.baseAt (work D t-1+2) = atStop D t := emit_length D hw
  rw [show work D t-1+2 = work D t + 1 by omega,next_base,
    show b.turn (work D t) = _ from drain_at_work num] at span
  change b.baseAt (work D t-1+1) + Pulse.send D t 336 (work D t-1) 0 + 3 = _
  rw [show work D t-1+1 = work D t by omega,← span]
  simp only [Pulse.send,ite_eq_right (show ¬work D t-1+1 < work D t by omega)]
  have positive : 3 ≤ (a1446 D t (work D t-1)).length := by
    simp only [a1446,List.length_append,List.length_singleton]
    omega
  omega


/-- The elected lane executes exactly two more actions before
relinquishing the allocation permit. -/
theorem last_three (h : Elected D H t (pos t)) (d : Nat) (lim : d < 3) :
    (actions D t)[Pulse.sendAt D t 336 (work D t-1) 0 + d]? =
      [.commitBoth t 336,waitAt t 152 ((work D t-1+2)%2),after][d]? := by
  let i := work D t-1
  let body := a1446 D t i
  let last := [Act.commitBoth t 336,waitAt t 152 ((i+2)%2),after]
  have suffix : List.IsSuffix last body := by
    let first := report D t 1333 112 ++ [waitAt t 304 (i%2)] ++ [waitAt t 88 (i%2)] ++
      [after] ++ Bundle.aK D t 1341 (acc i) ++ report D t 1376 312 ++ report D t 1381 120 ++
      [waitAt t 96 (i%2)] ++ [waitAt t 352 (i%2)] ++ [waitAt t 152 ((i+1)%2)] ++
      [after] ++ Bundle.a1507 D t 0 ++ Bundle.a1507 D t 1 ++ report D t 1502 144
    refine ⟨first ++ [Main.elect t 1507],?_⟩
    simp only [body,a1446,first,last,report,picked,gate,h.elect,↓reduceIte,List.append_assoc] <;> rfl
  obtain ⟨xs,eq⟩ := suffix
  have span : body.length = xs.length + 3 := by rw [← eq,List.length_append]; rfl
  have live := h.active.tiles.1
  have index : Pulse.sendAt D t 336 (work D t-1) 0 =
      (Load.mmaBook D t).baseAt (work D t) + xs.length := by
    change (Load.mmaBook D t).baseAt (work D t-1+1) + Pulse.send D t 336 (work D t-1) 0 = _
    rw [show work D t-1+1 = work D t by omega]
    simp only [Pulse.send,ite_eq_right (show ¬work D t - 1+1 < work D t by omega)]
    change _ + (body.length - 3) = _
    omega
  rw [index,Nat.add_assoc]
  change _ = last[d]?
  rw [List.getElem?_eq_getElem (show d < last.length from lim)]
  apply (Load.mma_exact D h.role h.even).get (show work D t < work D t-1+2 by omega)
  rw [drain_at_work live]
  change body[xs.length+d]? = _
  rw [← eq,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  exact List.getElem?_eq_getElem (show d < last.length from lim)

end Lachesis.Backward.Main.Life
#print axioms Lachesis.Backward.Main.Life.last_three
