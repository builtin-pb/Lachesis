import Kernels.SparseAttention.SharedOOrder
import Kernels.SparseAttention.SharedOReuse

/-! # All low shared accesses by softmax warps are staged output -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {e : H.E} {n c z : Nat} {R : Rec} {S : Cursor} {tick : Option MbOp}

theorem outgoing (O : Order H)
    (a : Actual H e t n R S tick) (hit : H.X.In e (sm c z)) (hz : z < 204800)
    (cons : Consumed H.runs t S tick R) : ∃ B wr, Outgoing H c z e B wr := by
  obtain ⟨_,_,x⟩ := Panel.tag O.clock a hit hz cons
  cases x with
  | write w => exact ⟨_,_,w.outgoing O.clock hit⟩
  | read r => exact ⟨_,_,r.outgoing O.clock hit⟩

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.outgoing
