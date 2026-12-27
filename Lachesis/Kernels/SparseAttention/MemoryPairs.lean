import Kernels.SparseAttention.MemoryLastOutput
import Kernels.SparseAttention.MemoryLastKeep
import Kernels.SparseAttention.MemoryLastMatrix
import Kernels.SparseAttention.SharedPPublish

/-! # Every tensor handoff selects its designated writer -/

namespace Lachesis.SparseAttention.Memory
open Front

theorem Order.pairs {k : KLaunch} {d : KDecoded} {H : History k d} {c : Fin k.nctas}
    {r p I : Nat} (O : Order H) (life : Lifetime H)
    (vis : Visit k c 0 0 (tasks k H.runs c) r p I) (W : Mma.VisitWitness H c r p I)
    {F : Soft.Family k H.runs c r I} (st : F.Stamped H.AtTick) :
    Mma.Pairs W.events F (Mma.LastCell H.X) (Layout.Between H.X) := by
  refine ⟨fun _ hj _ hi => last_copy O life vis W hj hi,
    fun _ hj _ hi nz => last_score O life vis W hj hi nz,
    fun _ hj _ hu _ hi nz => last_product O life vis W hj hu hi nz,
    fun _ hj _ hb _ hh _ hl => last_fetch O life vis W st hj hb hh hl,
    Publication.publish O vis st W,?_,?_,?_⟩
  · intro j hj nz h hh e he b no
    exact last_keep O life vis W st hj nz (show b < 2 by unfold b;omega) hh no he
  · intro j hj nz b hb h hh s yes e he _ off
    exact last_scale O life vis W st hj nz hb hh yes he
  · intro b hb h hh y _ a ha z hz
    exact last_output O life vis W st hb hh ha hz

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Order.pairs
