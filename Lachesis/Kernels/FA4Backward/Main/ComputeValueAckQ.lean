import Kernels.FA4Backward.Main.ComputeValueAcknowledge
import Kernels.FA4Backward.Main.ComputeValuePostQ
import Kernels.FA4Backward.Main.PulseTickets
import Kernels.FA4Backward.Main.PulseRelay
import Kernels.FA4Backward.Main.ReduceTrace
import Kernels.FA4Backward.Main.LoadReadHost

/-! # The dQ multicast is observed before either tensor-load instruction -/

namespace Lachesis.Backward.Main.Reduce
open Front Setup Issuer Pulse

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S}
  {pos : S.Thread → Nat → Nat} {P : Exec.Ring.Plan Word H.E}
  {t u : S.Thread} {i j : Nat} {b g : Nat → Nat} {l : List Record}

theorem page (D : Setup S) (t : S.Thread) (i : Nat) :
    (reduceBook D t).baseAt i = (prologue D t ++ [firstAction t]).length+3+i*stride D t := by
  have stripSize (j s : Nat) : (strip D t j s).length = width D t := by
    by_cases hw : warp t = 0 <;> by_cases hl : lane t = leader D t <;>
      simp [width,strip,writes4,issueActs,gate,picked,hw,hl]
  have singleSize (j : Nat) : (iteration D t j).length = stride D t := by
    rw [iteration,List.length_append,strips]
    simp [List.length_flatMap,stripSize,stride,leading,loadActs] <;> omega
  simp [reduceBook,Load.Book.baseAt,Load.Book.page,Load.lead,start,List.length_flatMap,singleSize]

theorem query_notice (path : Evidence D H pos P) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (h : Elected D H t b) (hu : Active D u)
    (index : (schedule (actions D) (Main.finish D) u).Positions u 0 (H.runs u) (actions D u) l g)
    (rank : block u = block t+j) (hj : j < 2)
    (hw : warp u < 4) (hi : i < work D t) (k : Nat) :
    Notice H P t (b (Issuer.site D t (dqAt D t i 1 7))) u
      (g ((prologue D u ++ [firstAction u]).length+3+i*stride D u+2+k)) 144 i := by
  have turn : i < work D u := by
    have eq := (Load.peer_indices D h.even rank hj).2.2.2
    rw [work,firstTile,eq]
    exact hi
  refine path.acknowledge all hc h hu index rank hj
    (ticket144 h.active ⟨h.role,h.even⟩ h.elect hi hj) (by decide)
    (h.query_end hi) (reduce_test hw turn) (k:=(reduceBook D u).baseAt i+1) ?_ ?_ ?_
  · exact (reduce_exact D hw).get (x:=1) (i:=i) turn rfl
  · simp
  rw [page]
  omega

end Lachesis.Backward.Main.Reduce
#print axioms Lachesis.Backward.Main.Reduce.query_notice
