import Kernels.SparseAttention.SharedPayload
import Kernels.SparseAttention.MemoryReceipt
import Kernels.SparseAttention.MemoryLane
import Kernels.SparseAttention.MemoryActual
import Kernels.SparseAttention.SharedOType

/-! # The shared output stage at the end of a row

The final PV release admits the output writer and sender. The
drain arrival on the following row returns this stage to gather. -/

namespace Lachesis.SparseAttention.Memory
open Front Progress

variable {k : KLaunch} {d : KDecoded}

def Shared (H : History k d) (c : Nat) (e : H.E) :=
  H.X.proxy e = .async ∧ ∀ l, H.X.In e l → ∃ o, l = sm c o

structure Outgoing (H : History k d) (c z : Nat) (e : H.E) (B : Nat) (wr : Bool) : Prop where
  here : H.X.IsMemOp e ∧ H.X.In e (sm c z) ∧ ¬H.X.IsInit e
  payload : Payload H c e
  writes : H.X.Writes e ↔ wr = true
  generic : wr = true → H.X.proxy e = .generic
  atStage : z / 65536 = B % 3
  detail : Panel.Tagged H c z e B wr
  lane : ∃ t : Thread k, ∃ w p I,
    t.1.val = c ∧ wp t < 4 ∧ Visit k t.1 0 0 (tasks k H.runs t.1) w p I ∧
    B+1 = I+tiles k w ∧
    (∃ j wait v, H.AtTick t j (pvMark B) ∧
      H.X.ev wait = .own t (t,j) 1 (CLC.waited t.1 (229464+8*(B%3)) (B/3+1) v) ∧
      ∀ x, H.X.In x (sm c z) → Shared H c x → x ≠ e → H.X.BaseCause x wait → H.X.Cause x e) ∧
    ∀ j a v, H.AtTick t j (.arrive 229560 (p+1) t.2) →
      H.X.ev a = .own t (t,j) 0 (Mma.arrival t.1 229560 v) →
      ∀ y, H.X.In y (sm c z) → Shared H c y → e ≠ y → H.X.BasePath a y → H.X.Cause e y

end Lachesis.SparseAttention.Memory
