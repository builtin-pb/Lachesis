import Kernels.AllReduce.Ring.Slots

/-! # Raw events at the slots

The labels keep just the instruction's operand, the physical rank,
the aligned word's offset, and the enclosing call. In particular the
reader is tagged without assuming which store it saw.
-/

namespace Lachesis.AllReduce.History
open Front

variable {S : Launches} {C : Calls} (H : History S C)

def slotRead (j r b : Nat) (e : H.E) : Prop :=
  r < 8 ∧ ∃ t : S.Thread, ∃ i k use v, t.1.val/16 = j ∧
    H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val r b 4,.read (.strong .relaxed .sys) use v⟩)

def slotSend (j r b : Nat) (e : H.E) : Prop :=
  r < 8 ∧ ∃ t : S.Thread, ∃ i k a v, t.1.val/16 = j ∧ (a = r ∨ a = 14+r) ∧
    H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val a b 4,.write (.strong .relaxed .sys) v⟩)

def slotClear (j r b : Nat) (e : H.E) : Prop :=
  r < 8 ∧ ∃ t : S.Thread, ∃ i k v, t.1.val/16 = j ∧
    H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val r b 4,
      .rmw (.strong (.relaxed,.relaxed) .sys) (.atom (.alu (.min 32 true)) [2^31] 4)
        (some .ret) v⟩)

end Lachesis.AllReduce.History
