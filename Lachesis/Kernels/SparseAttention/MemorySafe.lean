import Kernels.SparseAttention.MemoryQuery
import Kernels.SparseAttention.MemoryScore
import Kernels.SparseAttention.MemoryValue

/-! # Tensor Memory race freedom, including partial executions -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c h z : Nat}

private theorem outside (clock : Bank.Clock H) (life : Lifetime H)
    (high : 464 ≤ z) : ¬H.X.RaceAt (.cell c h z) := by
  rintro ⟨e,f,wr,mem,ni,nj,inE,inF,unit,weak,ab,ba,_⟩
  have ne := Exec.ne_of_conflict wr ni unit weak
  by_cases plain : H.X.issueOf e = none
  · rcases life (.inr wr) inE ni plain with first|last
    · exact ab (first _ mem inF nj ne.symm)
    · exact ba (last _ mem inF nj ne.symm)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,use⟩ := tensor clock inE plain
  cases use.site with
  | copy _ hi _ | query _ _ hi _ => have := Layout.q_range hi;omega
  | _ => omega

theorem Order.tensor_safe (O : Order H) (life : Lifetime H) (c h z : Nat) :
    ¬H.X.RaceAt (.cell c h z) := by
  by_cases p : z < 256
  · exact (ProductCell.ranked O life p).safe
  by_cases q : z < 400
  · exact (Query.ranked O life (by omega)).safe
  by_cases s : z < 464
  · exact (ScoreCell.ranked O life (by omega)).safe
  exact outside O.clock life (by omega)

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Order.tensor_safe
