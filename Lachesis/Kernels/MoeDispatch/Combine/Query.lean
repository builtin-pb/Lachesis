import Kernels.MoeDispatch.Combine.Routes

/-! # The two map words needed by warp one
Only the index is read at a non-destination. -/

namespace Lachesis.Dispatch.Combine
open Front Exec

abbrev Router := Nat → Nat → Nat → Routes

def cell (κ r off x u : Nat) := heapBytes κ r (off + (32*x + 4*u)) 4

variable {S : Launches} {C : Calls}

structure Answers (H : History S C) (route : Router) : Prop where
  valid : ∀ j < C.count, ∀ r < 8, ∀ x, (route j r x).Valid (C.slots j)
  map : ∀ {t : S.Thread} {i k : Nat} {e : H.E} {v : Val} {off : Nat},
    t.1.val/8%6 = 5 → t.2.1.val < C.rows (t.1.val/48) (t.1.val%8) →
    (t.2.2.val%32) < 8 → (off = At.ranks ∨ off = At.indices C.capacity) →
    H.X.ev e = .own t (t,i) k (.acc ⟨cell t.1.val (t.1.val%8) off t.2.1.val (t.2.2.val%32),
      .read .weak .ret v⟩) →
    let a := route (t.1.val/48) (t.1.val%8) t.2.1.val
    v = .num (if off = At.ranks then a.rank (t.2.2.val%32) else a.ticket (t.2.2.val%32))

end Lachesis.Dispatch.Combine
