import Kernels.SparseAttention.Execution
import Kernels.SparseAttention.Code

/-! # Shared scratch for exchanging score halves, peaks and sums -/

namespace Lachesis.SparseAttention.Soft
open Front

def PeerByte (o : Nat) : Prop :=
  204800 ≤ o ∧ o < 221184 ∨ 229664 ≤ o ∧ o < 230688

def PeerOnly {k : KLaunch} {d : KDecoded} (H : History k d) : Prop :=
  ∀ o, PeerByte o → ∀ c e, H.X.Writes e → H.X.In e (sm c o) → ¬H.X.IsInit e →
    ∃ t i ys v, wp t < 4 ∧ H.X.ev e = .own t (t,i) 0 (.acc ⟨ys,.write .weak v⟩)

end Lachesis.SparseAttention.Soft
