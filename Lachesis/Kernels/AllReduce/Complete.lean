import Kernels.AllReduce.Safe
import Kernels.AllReduce.ResultOutput
import Kernels.AllReduce.Static.Linked

/-! # Reading the result of a complete run

Every participant has reached an explicit exit. The slots and transfer paths supply the input and output words. The two butterfly exchanges identify the registers received from each partner. -/

namespace Lachesis.AllReduce.History
open Front

theorem result {S : Launches} {C : Calls} (H : History S C) (full : S.prog.Executes H.runs H.X)
    (done : S.prog.Complete H.runs) : Output S C H.X := by
  obtain ⟨P,aligned,⟨K⟩,⟨N⟩⟩ := H.observed_paths full
  have exits := H.complete_exit full done (clean P aligned K N)
  let ord : H.BlockOrdered := bar_ordered P aligned K N
  exact (buffers P aligned K N).output full exits N
    (fun _ h => (Control.of_plans_norm_first P aligned K N ord h).symm)
    (fun _ h => Control.of_plans_grid P aligned K N ord h)
    (fun _ _ => rfl) (linked P aligned K N exits)

#print axioms result

end Lachesis.AllReduce.History
