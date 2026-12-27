import Kernels.AllReduce.Paths
import Kernels.AllReduce.Meet.Progress
import Kernels.AllReduce.OrderHangRound
import Kernels.AllReduce.End

/-! # A least unfinished group cannot stop for good

Use one group of eight launches at a time. A push needs no later launch to unblock its polls. The norms can finish their warp and CTA meetings and then the final count. -/

namespace Lachesis.AllReduce
open Front

theorem progress {S : Launches} {C : Calls}
    (hc : Contract C S [text.program,normText.program])
    (ha : S.Admits [text.program,normText.program]) : ¬S.prog.Hangs := by
  apply no_hang hc ha Stall.terminal
  · intro σ j n _ round
    obtain ⟨P,⟨K⟩,⟨N⟩⟩ := σ.H.paths
    obtain ⟨t,hk,b,hb⟩ := round.pending
    exact round.no_push (History.buffers P (fun t => σ.aligned (P t)) K N) hk (by omega) hb
  · intro σ j n row round
    obtain ⟨P,⟨K⟩,⟨N⟩⟩ := σ.H.paths
    exact σ.no_norm P K N row round

end Lachesis.AllReduce
