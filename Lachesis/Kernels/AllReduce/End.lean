import Kernels.AllReduce.EndStuck
import Kernels.AllReduce.EndNorm
import Kernels.AllReduce.Buffers

/-! # A stopped thread with all events present has exited -/

namespace Lachesis.AllReduce.Stall
open Front History

variable {S : Launches} {C : Calls} (σ : Stall S C)

theorem terminal : σ.Terminal := by
  classical
  intro t present z run stop
  by_cases done : Exited (S.prog.env t) z
  · exact σ.H.run_exit present σ.clean run done
  obtain ⟨Q,live,err⟩ := σ.stuck present run done stop
  let P : ∀ u, σ.H.Prefix u := Function.update (fun u => Classical.choice (σ.H.of_issued u)) t Q
  have h : P t = Q := Function.update_self _ _ _
  rw [←h] at live err
  let aligned := fun u => σ.aligned (P u)
  let K : PushPlans P := fun u hp => Classical.choice (Push.trace (P u) hp)
  let N : NormPlans P := fun u hn => Classical.choice (Norm.trace (P u) hn)
  let ordered : σ.H.BlockOrdered := bar_ordered P aligned K N
  exfalso
  rcases lt_or_ge (t.1.val%16) 8 with hp|hn
  · exact (buffers P aligned K N).push_step hp present live err
  · exact (Control.of_plans P aligned K N ordered).norm_step (N t hn) hn
      (Control.of_plans_norm_first P aligned K N ordered hn).symm present live err

end Lachesis.AllReduce.Stall
#print axioms Lachesis.AllReduce.Stall.terminal
