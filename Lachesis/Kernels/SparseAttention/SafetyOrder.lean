import Kernels.SparseAttention.BankRules
import Kernels.SparseAttention.BankSync
import Kernels.SparseAttention.BankPassed
import Kernels.SparseAttention.MemoryReceipt

namespace Lachesis.SparseAttention.History
open Front

theorem order {k : KLaunch} {d : KDecoded} (H : History k d) : Memory.Order H :=
  ⟨Bank.clock H,(Bank.clock H).rules,(Bank.clock H).synced⟩

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.order
