import Kernels.AllReduce.Order
import Kernels.AllReduce.CountMapping

/-! # The block count of one rank

The labels below are facts for the norm's trace to supply. The increment is a unit of its own. A poll here is the blocking stage of the spin. The first test never writes, and the argument about how much the spin saw does not use it. -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} (H : History S C)

structure Counter (r : Nat) where
  rank : r < 8
  released : H.Released
  inc : Nat → Nat → H.E → Prop
  poll : Nat → H.E → Prop
  reset : Nat → H.E → Prop
  adds : ∀ {j b a}, inc j b a → ∃ (t : S.Thread), ∃ i q k v,
    t.1.val = norm j r ∧ t.2.1.val = b ∧ H.X.ev i = .own t q k (.issue .elem) ∧
    H.X.ev a = .unit i ⟨heapBytes t.1.val 8 32 4,
      .rmw (.strong (.relaxed, .release) .gpu) (.atom (.alu (.add 32)) [1] 4) none v⟩
  polls : ∀ {j p}, poll j p → ∃ (t : S.Thread), ∃ q k v, t.1.val = norm j r ∧
    H.X.ev p = .own t q k (.acc ⟨heapBytes t.1.val 8 32 4,
      .read (.strong .relaxed .sys) (.wait (.cmp .lt 32 false (C.rows.getD j 0) true)) v⟩)
  resets : ∀ {j z}, reset j z → ∃ (t : S.Thread), ∃ q k, t.1.val = norm j r ∧
    H.X.ev z = .own t q k (.acc ⟨heapBytes t.1.val 8 32 4, .write .weak 0⟩)
  once : ∀ {j b a a'}, inc j b a → inc j b a' → a = a'
  writes : ∀ {w l}, l ∈ globalBytes (8+r) 32 4 → H.X.Writes w → H.X.In w l →
    H.X.IsInit w ∨ (∃ j b, inc j b w) ∨ ∃ j, reset j w
  heard : ∀ {j z}, reset j z → ∃ p, poll j p
  later : ∀ {j p z}, poll j p → reset j z → H.X.po p z
  done : ∀ {j} {t : S.Thread} {e q k}, t.1.val = norm j r → t.2.1.val = 0 → t.2.2.val = 0 →
    H.X.ev e = .own t q k .exit → ∃ z, reset j z

end Lachesis.AllReduce.History
