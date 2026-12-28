import Kernels.AllReduce.Order
import Kernels.AllReduce.CountMapping
import Kernels.AllReduce.Ring.Slot
import Kernels.AllReduce.Ring.Clear
import Kernels.AllReduce.Ring.Thread
import Kernels.AllReduce.Ring.Word

/-!
# The two texts' commitments at the slots

A route records the sending rank, the allocation number through which
the sender stores and the launch that polls the word. A rank sends its
shard to one memory and a completed sum to all eight.

`History.Slots` is the interface to the traces. In particular an exited
reader need only supply *one* nonempty read per word. This can be an
early vector component or the scalar wait itself. No assumption is made
here about the four words of a final vector agreeing. Nor does one
thread clear a whole slot: `cleared` says which words are a thread's.
-/

namespace Lachesis.AllReduce
open Front Exec

inductive Route (C : Calls) (j r b : Nat) : Nat → Nat → Nat → Prop
  | shard {row q lane w : Nat} :
      row < C.rows.getD j 0 → q < 8 → lane < 896 → w < 4 → row%8 = r →
      b = C.shardSlot j row q lane + 4*w → Route C j r b q r (push j r)
  | sum {row lane w : Nat} :
      row < C.rows.getD j 0 → lane < 896 → w < 4 →
      b = C.sumSlot j row lane + 4*w → Route C j r b (row%8) (14+r) (norm j r)

namespace History
variable {S : Launches} {C : Calls} (H : History S C)

structure Slots where
  released : H.Released
  /-- Call, physical memory, aligned byte offset and event. -/
  send : Nat → Nat → Nat → H.E → Prop
  read : Nat → Nat → Nat → H.E → Prop
  clear : Nat → Nat → Nat → H.E → Prop
  uses : ∀ {r b l e}, r < 8 → b < 3*C.size → b%4 = 0 → l ∈ globalBytes r b 4 →
    H.X.IsMemOp e → ¬H.X.IsInit e → H.X.In e l →
      ∃ j, (send j r b e ∨ clear j r b e) ∨ read j r b e
  sends : ∀ {j r b e}, send j r b e → H.PastGrid e ∧
    ∃ t : S.Thread, ∃ q k a s reader v, Route C j r b s a reader ∧ t.1.val = push j s ∧
      H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val a b 4, .write (.strong .relaxed .sys) v⟩) ∧
      v < 2^32 ∧ v ≠ 2^31
  reads : ∀ {j r b e}, read j r b e → ∃ t : S.Thread, ∃ q k a s use v,
    Route C j r b s a t.1.val ∧
    H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val r b 4, .read (.strong .relaxed .sys) use v⟩) ∧
    (t.1.val % 16 < 8 → H.PastGrid e)
  clears : ∀ {j r b e}, clear j r b e → H.PastGrid e ∧ Due (C.prior j) b ∧
    ∃ t : S.Thread, ∃ q k v, t.1.val = push j r ∧
      H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val r b 4,
        .rmw (.strong (.relaxed, .relaxed) .sys) (.atom (.alu (.min 32 true)) [2^31] 4) (some .ret) v⟩)
  send_once : ∀ {j r b x y}, send j r b x → send j r b y → x = y
  clear_once : ∀ {j r b x y}, clear j r b x → clear j r b y → x = y
  shard_test : ∀ {j n row lane s w} {t : S.Thread} {e q k},
    C.rows[j]? = some n → row < n → lane < 896 → s < 8 → w < 4 →
    t.1.val = push j (row%8) → t.2.1.val % n = row → 128*(t.2.1.val/n)+t.2.2.val = lane →
    H.X.ev e = .own t q k .exit →
    ∃ x, read j (row%8) (C.shardSlot j row s lane + 4*w) x ∧ H.X.rv x ≠ .num (2^31)
  sum_test : ∀ {j n r row lane w} {t : S.Thread} {e q k},
    C.rows[j]? = some n → r < 8 → row < n → lane < 896 → w < 4 →
    t.1.val = norm j r → t.2.1.val = row → t.2.2.val = lane →
    H.X.ev e = .own t q k .exit →
    ∃ x, read j r (C.sumSlot j row lane + 4*w) x ∧ H.X.rv x ≠ .num (2^31)
  cleared : ∀ {j n r row lane p d i} {t : S.Thread} {e q k},
    C.rows[j]? = some n → r < 8 → row < n → lane < 896 → p < (C.prior j).parts → d < 4 →
    Calls.stride n row lane i < ((C.prior j).due p + 15)/16 →
    t.1.val = push j r → t.2.1.val % n = row → 128*(t.2.1.val/n)+t.2.2.val = lane →
    H.X.ev e = .own t q k .exit →
    ∃ x, clear j r ((C.prior j).clearBase p + 4*Calls.word (((C.prior j).due p + 15)/16) (Calls.stride n row lane i) d) x

variable {H}

/-- Fix one physical word across the entire sequence. -/
def Slots.word (B : H.Slots) (r b : Nat) : Word (Option Nat × Loc) H.E where
  fp := globalBytes r b 4
  phase := C.phase b
  push j := B.send j r b
  read j := B.read j r b
  clear j := B.clear j r b

end History
end Lachesis.AllReduce
