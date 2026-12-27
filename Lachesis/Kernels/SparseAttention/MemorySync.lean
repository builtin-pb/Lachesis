import Kernels.SparseAttention.BankPlan
import Kernels.SparseAttention.MmaProfileCommit

/-! # Applying phase synchronization to Tensor Core handoffs

A releasing contribution can be the producer's own arrival or the
unit signal on its behalf. Both use the same acquire from the
second stage of the consumer's wait. -/

namespace Lachesis.SparseAttention.Bank
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d}

def Synced (H : History k d) : Prop :=
  ∀ {s t : Thread k} {i j o phase seat} {a q : H.E} {op : Upd} {v : Val},
    s.1 = t.1 → Cell o →
    H.AtTick s i (.arrive o phase seat) → H.AtTick t j (.wait o (phase+1)) →
    Pays H s i o a op → H.X.rel a →
    H.X.ev q = .own t (t,j) 1 (CLC.waited t.1 o (phase+1) v) → H.X.Sync a q

theorem Synced.matrix (sync : Synced H) : Mma.Synced H := by
  constructor
  · intro s t i j o phase seat hc cell atA atW a w x y ha hw
    have paid : Pays H s i o a (.mb 1 0) := .own ha trivial
    exact sync hc cell atA atW paid (by rw [Exec.rel,ha,Exec.acc?,ha]; rfl) hw
  · intro s t i j o phase hc cell atA atW issuer a w x y hu ha hw
    exact sync hc cell atA atW (.signal hu ha)
      (by rw [Exec.rel,ha,Exec.acc?,ha]; rfl) hw

end Lachesis.SparseAttention.Bank
#print axioms Lachesis.SparseAttention.Bank.Synced.matrix
