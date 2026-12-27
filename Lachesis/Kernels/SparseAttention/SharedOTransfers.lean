import Kernels.SparseAttention.SharedOSites
import Kernels.SparseAttention.MemoryInputRank

/-! # Each output strip reads the last vector stores of the row -/

namespace Lachesis.SparseAttention.Memory
open Front Exec Output

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c : Fin k.nctas} {r I : Nat}

theorem transfers (O : Order H) (he : (k.prog d).Executes H.runs H.X)
    {F : Soft.Family k H.runs c r I} (st : F.Stamped H.AtTick) :
    Output.Transfers F H.X (Output.Last H.X) := by
  intro h hh elect j hj issue rd a src t head read l hl v hv wr fp n lane write
  intro y hy ni overlap ne
  obtain ⟨loc,hit,inside⟩ := overlap
  have wt : wp (F.thread 0 h) < 2 := by rw [F.warp (by decide) hh]; omega
  obtain ⟨z,hz,rfl,bank,w⟩ := Panel.writer O he st wt hl hj hv write inside
  have send := Panel.reader O he st hh elect hj head read hz bank
  let R := Input.ranked O he c z hz
  have source : R.uses wr (8*(I+tiles k r-1)+4) := Input.Use.output w
  have target : R.uses rd (8*(I+tiles k r-1)+4+1) := Input.Use.output send
  exact R.exclude source target (fun written => by cases send.writes.mp written)
    R.adjacent hy hit ni ne (fun _ => by rw [operand?,acc?,read];rfl)

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.transfers
