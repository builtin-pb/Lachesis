import Kernels.FA4Backward.Main.ComputeValueAcknowledge
import Kernels.FA4Backward.Main.ComputeValuePost
import Kernels.FA4Backward.Main.ComputeValueBurst
import Kernels.FA4Backward.Main.PulseTickets

/-! # The last two publications precede their respective epilogues -/

namespace Lachesis.Backward.Main.Final
open Front Setup Pulse Issuer

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S}
  {pos : S.Thread → Nat → Nat} {P : Exec.Ring.Plan Word H.E}
  {t u : S.Thread} {j : Nat} {b g : Nat → Nat} {l : List Record}

theorem kv_notice (path : Evidence D H pos P) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (h : Elected D H t b) (hu : Active D u)
    (index : (schedule (actions D) (finish D) u).Positions u 0 (H.runs u) (actions D u) l g)
    (rank : block u = block t+j) (hj : j < 2)
    (hw : 4 ≤ warp u ∧ warp u < 12) (x : Grad) (s : Nat) :
    Notice H P t (b (site D t (if x = .v then dvAt (work D t-1) 7 else dkAt D t (work D t-1) 7)))
      u (g ((Load.statBook D u).baseAt (work D u)+atBurst D u x s))
      (if x = .v then 112 else 120) 0 := by
  obtain ⟨seen,after⟩ := location D hw x
  have ready : waitAt D u x+1 < (Load.statBook D u).baseAt (work D u)+atBurst D u x s := by
    unfold waitAt
    rw [Nat.add_assoc]
    exact Nat.add_lt_add_left (burst_past D u x s) _
  by_cases v : x = .v
  · simp only [ite_eq_left v] at seen ⊢
    exact path.acknowledge all hc h hu index rank hj
      (ticket112 h.active ⟨h.role,h.even⟩ h.elect hj) (by decide)
      h.value_end seen after (by omega) ready
  simp only [ite_eq_right v] at seen ⊢
  exact path.acknowledge all hc h hu index rank hj
    (ticket120 h.active ⟨h.role,h.even⟩ h.elect hj) (by decide)
    h.key_end seen after (by omega) ready

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.kv_notice
