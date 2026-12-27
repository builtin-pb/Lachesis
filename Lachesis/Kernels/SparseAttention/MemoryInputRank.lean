import Kernels.SparseAttention.SafetyFromPanel
import Kernels.SparseAttention.MemoryInputUse
import Kernels.SparseAttention.BankFences
import Kernels.SparseAttention.MmaProfileRank

/-! # Ranking every input and output stage, including partial prefixes -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d}

namespace Input

def ranked (O : Order H) (he : (k.prog d).Executes H.runs H.X) (c z : Nat) (hz : z < 204800) :
    Mma.Ranked H.X (sm c z) where
  uses := Use H c z
  present {_ _} a := a.present
  cover _ mem hit ni := .inr (cover O he hz mem hit ni)
  alone {_ _ _} a dst := a.alone O dst
  earlier {_ _ _ _} a dst wr lt _ := by
    rcases a.split with ⟨_,x⟩|⟨_,_,x,rfl⟩ <;> rcases dst.split with ⟨_,f⟩|⟨_,_,f,rfl⟩
    · exact x.earlier O he O.fences f wr lt
    · exact x.toPanel O he O.fences f wr lt
    · exact Traffic.fromPanel O he x f wr lt
    · exact x.earlier O f lt wr

end Input

theorem Order.shared (O : Order H) (he : (k.prog d).Executes H.runs H.X)
    {c z : Nat} (hz : z < 204800) {done : Prop} : Secure H (sm c z) done :=
  sharedSecure (Input.ranked O he c z hz).safe (O.payload he hz)

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Order.shared
