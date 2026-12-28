import Kernels.FA4Backward.Main.ComputeValueSeats
import Kernels.FA4Backward.Main.ComputeValueEvents
import Kernels.FA4Backward.Main.ComputeValueSent

/-! # The wait following each producer's two stores -/

namespace Lachesis.Backward.Main.Compute.Logged
open Front Setup Script Pulse
open private statBase from Kernels.FA4Backward.Main.ComputeValueAcks

set_option maxHeartbeats 1300000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S}
  {C : Logged D H} {pos : S.Thread → Nat → Nat} {P : Exec.Ring.Plan Word H.E}

theorem stores_early (p : Producer D) (d : Nat) :
    p.tensorSite d < (beforeFlush D p.t p.i d).length := by
  unfold Producer.tensorSite beforeFlush Transfer.dStart
  have len : (lowActs p.t p.i).length ≥ 17 := by
    simp [lowActs,a2375,a2392,Stats.actions,a2500] <;> omega
  have len' : (highActs p.t p.i).length ≥ 14 := by
    simp [highActs,a2544,Stats.actions,a2652,reuse] <;> omega
  have prob : (probActs p.t).length = 22 := by simp [probActs,Stats.actions]
  split_ifs <;> simp only [List.length_append,prob,show (a1723 p.t p.i).length = 3 from rfl,
    show (a1735 p.t).length = 2 from rfl] <;> omega

theorem flushed (path : Evidence D H pos P) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (p : Producer D) (placed : C.Placed p) (d : Nat) :
    let i := flushAt D p.t p.i d
    ∃ a f, H.X.ev a = .own p.t (p.t,pos p.t i) 2 (.asyncWait (.tc true)) ∧
      H.X.ev f = .own p.t (p.t,pos p.t (i+1)) 0 (.fence .tcBefore) ∧
      C.pos p (p.tensorSite d) < pos p.t i ∧ pos p.t i < pos p.t (i+1) := by
  have hw := And.intro p.lo p.hi
  have atWait := flush_position hw p.turn d
  obtain ⟨a,ha⟩ := path.transfer all hc p.active atWait
  obtain ⟨f,hf⟩ := path.fence all hc p.active (flush_fence hw p.turn d)
  refine ⟨a,f,ha,hf,?_,(path.emb p.active).mono (Nat.lt_succ_self _)⟩
  obtain ⟨_,orig,order,eq⟩ := placed
  obtain ⟨_,_,index⟩ := (path.emb p.active).finish (Main.complete all hc p.active)
  rw [eq,statBase,p.active.align_point index order atWait rfl]
  exact order.mono (Nat.add_lt_add_left (stores_early p d) _)

end Lachesis.Backward.Main.Compute.Logged
#print axioms Lachesis.Backward.Main.Compute.Logged.flushed
