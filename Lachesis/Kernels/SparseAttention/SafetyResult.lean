import Kernels.SparseAttention.MmaProfileEnd
import Kernels.SparseAttention.MemoryPairs
import Kernels.SparseAttention.GrantLifetime
import Kernels.SparseAttention.MaskOrder
import Kernels.SparseAttention.BankWriters
import Kernels.SparseAttention.PeerOrder
import Kernels.SparseAttention.PeerProgram
import Kernels.SparseAttention.Walked
import Kernels.SparseAttention.StartPath
import Kernels.SparseAttention.SafetyInputs
import Kernels.SparseAttention.SafetyOrder
import Kernels.SparseAttention.MemoryInputRank
import Kernels.SparseAttention.SharedOTransfers
import Kernels.SparseAttention.Results

/-! # Every completed launch delivers the result for every row -/

namespace Lachesis.SparseAttention
open Front

theorem completed : Results text := by
  intro d dec k host admitted runs run full E X he ok
  let H : History k d := .of ⟨host,admitted,dec⟩ run.issued he ok
  have paths := History.paths (H := H) he full
  have O := H.order
  have sync := Bank.Synced.matrix O.sync
  refine paths.output full he H.started sync ?_
  intro c r p I _ live vis
  obtain ⟨⟨W⟩,F,timed,st⟩ := paths.profiles full he live vis
  refine ⟨W,F,O.pairs O.lifetime vis W st,st,
    O.inputs he (Memory.Input.ranked O he) (fun _ _ _ _ _ => Iff.rfl) vis W,
    F.ordered timed he H.peers ?_,paths.maskOrder full he sync vis F st,
    timed,Memory.transfers O he st⟩
  intro t active hw
  obtain ⟨_,_,path⟩ := paths t active
  exact Soft.serial hw path

end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.completed
