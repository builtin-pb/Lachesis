import Kernels.AllReduce.Ring.Slots
import Kernels.AllReduce.SharedShape
import Kernels.AllReduce.NormData
import Kernels.AllReduce.PushData

/-! # Events and register values of a completed row

The sender on each rank places four words in the first half of the
buffer. The owner of this row sums all eight ranks, publishing the
same four new words to all. Each rank receives them in its norm. -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}
variable (B : H.Slots) (D : H.DynamicRows)

/-- A final word of the polling vector. Its own read passed the test
or it was reloaded after the test of this same word passed. -/
def Slots.LastRead (j r b v : ℕ) : Prop :=
  ∃ e, B.read j r b e ∧ Loaded 4 (H.X.rv e) v ∧
    (H.X.rv e ≠ .num (2^31) ∨ ∃ a, B.read j r b a ∧ H.X.rv a ≠ .num (2^31) ∧ H.X.po a e)

/-- One word sent, prior to addition. Offset d is in words. -/
def Unicast (j row lane q d : ℕ) : Prop :=
  ∃ a e v w,
    H.TensorRead j q .shard (14336*row+16*lane+4*d) 4 a ∧ Loaded 4 (H.X.rv a) v ∧
    B.send j (row%8) (C.shardSlot j row q lane + 4*d) e ∧ H.X.wv e = .num w ∧
    bits w 0 16 = sent (bits v 0 16) ∧ bits w 16 16 = sent (bits v 16 16)

/-- One summing thread, including publication of the four words. -/
structure Broadcast (j row lane : ℕ) (R : ℕ → ℕ) : Prop where
  words : ∀ q < 8, ∀ d < 4, B.LastRead j (row%8) (C.shardSlot j row q lane + 4*d) (R (150+4*q+d))
  data : PushData R
  narrow : PushNarrow R
  pack : PushPack R
  send : ∀ r < 8, ∀ d < 4, ∃ e, B.send j r (C.sumSlot j row lane + 4*d) e ∧
    H.X.wv e = .num (bits (R 595) (32*d) 32)

/-- One norm thread receives the sum and consumes the three shared rows. -/
structure Receive (j row r lane : ℕ) (t : S.Thread) (R : ℕ → ℕ) : Prop where
  launch : t.1.val = norm j r
  block : t.2.1.val = row
  thread : t.2.2.val = lane
  sum : ∀ d < 4, ∃ v a, B.LastRead j r (C.sumSlot j row lane + 4*d) v ∧
    D.sum t d a ∧ H.X.wv a = .num (v%2^32)
  load : ∀ g < 3, ∀ d < 4, ∃ e, D.load t g d e ∧
    Loaded 4 (H.X.rv e) (R ((if g=0 then 96 else if g=1 then 100 else 325)+d))

/-- The 896 threads of a norm block, with registers U indexed by thread. -/
structure Normalize (j row r : ℕ) (U : ℕ → ℕ → ℕ) : Prop where
  receive : ∀ i < 896, ∃ t, Receive B D j row r i t (U i)
  data : ∀ i < 896, NormData (U i)
  first : ∀ q < 28, Replies (fun i => U (32*q+i)) 95 280
  second : ∀ q < 28, Replies (fun i => U (32*q+i)) 301 305
  shared : ∀ i < 896, U i 301 = if i%32 < 28 then U (32*(i%32)) 294 else 0
  prenormed : ∀ i < 896, ∀ d < 2, ∃ e, D.tensors.store j r .prenormed (2*(896*row+i)+d) e ∧
    H.X.wv e = .num (U i (if d=0 then 139 else 136) % 2^64)
  output : ∀ i < 896, ∀ d < 2, ∃ e, D.tensors.store j r .output (2*(896*row+i)+d) e ∧
    H.X.wv e = .num (U i (if d=0 then 388 else 385) % 2^64)

end Lachesis.AllReduce.History
