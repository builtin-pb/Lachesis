import Kernels.FA4Backward.Main.ComputeValueReturn
import Kernels.FA4Backward.Main.ForwardEdges

/-! # The dQ relay waits for all lanes in its reducing warp -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Script Pulse Load
open private Reduce.initial_agree Reduce.cycles from Kernels.FA4Backward.Main.Reduce

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {i : Nat}

theorem reduce_cross (h : Active D t) (hw : warp t < 4) (hi : i < work D t) :
    Meeting.Scheduled D t (Named.slot D t ((reduceBook D t).baseAt i+6)) 2976
      (fun u => (reduceBook D u).baseAt i+6) := by
  refine ⟨h,?_⟩
  intro u sw
  have wu : warp u < 4 := sw.2.2 ▸ hw
  have iu := hi.trans_eq (work_eq D sw.2.1)
  refine ⟨(reduce_exact D wu).get (i:=i) (x:=6) iu rfl,?_⟩
  have pre : (((reduceBook D t).pre ++ (reduceBook D t).page i).filterMap point).length =
      (((reduceBook D u).pre ++ (reduceBook D u).page i).filterMap point).length := by
    have eq := Reduce.cycles D sw i i rfl
    change ((lead D t ++ Reduce.start t ++ Reduce.iterations D t 0 i).filterMap point).length =
      ((lead D u ++ Reduce.start u ++ Reduce.iterations D u 0 i).filterMap point).length
    simp only [List.filterMap_append,eq,Forward.lead_meter D sw,Reduce.initial_agree sw]
  have length (v : S.Thread) : 6 ≤ ((reduceBook D v).turn i).length := by
    change 6 ≤ (Reduce.iteration D v i).length
    simp [Reduce.iteration,Reduce.loadActs,Reduce.retire] <;> omega
  have count (v : S.Thread) : Forward.meter ((reduceBook D v).turn i) 6 = 3 := rfl
  rw [Forward.page D u (reduce_exact D wu) iu (length u),
    Forward.page D t (reduce_exact D hw) hi (length t),pre,count,count]

theorem reduce_positions (hw : warp t < 4) (hi : i < work D t)
    (el : lane t = leader D t) :
    (actions D t)[(reduceBook D t).baseAt i + 7]? = some Issuer.after ∧
    (actions D t)[(reduceBook D t).baseAt i + 8]? = some (fixed Compute.tcBefore) ∧
    (actions D t)[(reduceBook D t).baseAt i + 10]? =
      some (.signal (sharedBytes (Pulse.base (block t)) 152 8) .cluster .relaxed 0) := by
  refine ⟨(reduce_exact D hw).get (i:=i) (x:=7) hi ?_,
    (reduce_exact D hw).get (i:=i) (x:=8) hi ?_,(reduce_exact D hw).get (i:=i) (x:=10) hi ?_⟩
  all_goals simp only [reduceBook,Reduce.iteration,Reduce.retire,Reduce.release,Reduce.loadActs,
    picked,gate,el,↓reduceIte]; rfl

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.reduce_cross
#print axioms Lachesis.Backward.Main.Tensor.reduce_positions
