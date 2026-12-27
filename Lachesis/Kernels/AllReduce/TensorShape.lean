import Kernels.AllReduce.Order
import Kernels.AllReduce.CountMapping
import Kernels.AllReduce.Spec

/-! # Tensor events used by the proofs of safety and results -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} (H : History S C)

/-- A shard load, or the source read of a residual or weight copy.
Offsets and widths are bytes. -/
inductive TensorRead (j r : ℕ) : Arr → ℕ → ℕ → H.E → Prop
  | shard {t : S.Thread} {q k v off e}
      (rank : r < 8) (idx : t.1.val = push j r)
      (size : off + 4 ≤ Arr.shard.size (C.rows.getD j 0))
      (past : H.PastGrid e)
      (read : H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val 9 off 4,.read .weak .ret v⟩)) :
      TensorRead j r .shard off 4 e
  | copy {t : S.Thread} {q k v off x i e}
      (rank : r < 8) (idx : t.1.val = norm j r) (arr : x = Arr.residual ∨ x = .gamma)
      (size : off + 16 ≤ x.size (C.rows.getD j 0))
      (issue : H.X.ev i = .own t q k (.issue .cpAsync))
      (read : H.X.ev e = .unit i ⟨heapBytes t.1.val (9+x.nth) off 16,.read .weak (.feed .src) v⟩) :
      TensorRead j r x off 16 e

/-- Each norm thread writes two 64-bit words of each result tensor.
Completeness of a label is needed only when the thread has exited. -/
structure Tensors where
  released : H.Released
  store : ℕ → ℕ → Arr → ℕ → H.E → Prop
  stores : ∀ {j r x i e}, store j r x i e → r < 8 ∧ x.Written ∧ ∃ (t : S.Thread), ∃ q k v,
    t.1.val = norm j r ∧ i/2 = 896*t.2.1.val + t.2.2.val ∧
    H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val (9+x.nth) (8*i) 8,.write .weak v⟩)
  once : ∀ {j r x i e f}, store j r x i e → store j r x i f → e = f
  writes : ∀ {m b e}, 16 ≤ m → H.X.Writes e → ¬H.X.IsInit e → H.X.In e (byte m b) →
    ∃ j r x i, store j r x i e
  reads : ∀ {m b e}, 16 ≤ m → H.X.Reads e → H.X.In e (byte m b) →
    ∃ j r x off len, H.TensorRead j r x off len e
  done : ∀ {j r} {t : S.Thread} {e q k}, r < 8 → t.1.val = norm j r →
    H.X.ev e = .own t q k .exit → ∀ x, x.Written → ∀ d < 2,
    ∃ a, store j r x (2*(896*t.2.1.val + t.2.2.val)+d) a

end Lachesis.AllReduce.History
