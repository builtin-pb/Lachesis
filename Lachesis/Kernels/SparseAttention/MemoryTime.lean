import Kernels.SparseAttention.MemoryIndex
import Kernels.SparseAttention.BankUnique

/-! # Ordering record intervals by the preceding pipeline operation -/

namespace Lachesis.SparseAttention.Memory
open Front Progress
variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {s s' : Cursor} {i j n m : Nat} {a b : MbOp} {z y : Job}

theorem unique (clock : Bank.Clock H) (cell : Bank.Cell a.offset) : Unique H t a :=
  fun _ _ h g => clock.at_unique h g cell

theorem Prior.behind (clock : Bank.Clock H)
    (h : Prior H t j s') (mark : s'.mark = some b)
    (cb : Bank.Cell b.offset) (hy : y ∈ work k H.runs t.1) (last : Pulse t y ⟨m,.tick b⟩)
    (ca : Bank.Cell a.offset) (hz : z ∈ work k H.runs t.1) (first : Pulse t z ⟨n,.tick a⟩)
    (lt : n < m) : ∃ i < j, H.AtTick t i a := by
  obtain ⟨q,qj,at_,_⟩ := h _ mark
  obtain ⟨i,iq,pre⟩ := clock.behind at_ (clock.at_rank at_ cb hy last) hz first ca lt
  exact ⟨i,iq.trans qj,pre⟩

theorem Prior.until (clock : Bank.Clock H)
    (h : Prior H t i s) (mark : s.mark = some a)
    (ca : Bank.Cell a.offset) (hz : z ∈ work k H.runs t.1) (first : Pulse t z ⟨n,.tick a⟩)
    (at_ : H.AtTick t j b)
    (cb : Bank.Cell b.offset) (hy : y ∈ work k H.runs t.1) (last : Pulse t y ⟨m,.tick b⟩)
    (lt : n < m) : i ≤ j := by
  obtain ⟨q,_,prev,_,_,pos⟩ := h _ mark
  obtain ⟨u,uj,pre⟩ := clock.behind at_ (clock.at_rank at_ cb hy last) hz first ca lt
  obtain rfl := clock.at_unique prev pre ca
  have l := clock.before prev ca uj
  have eq := pos ca
  by_contra! bad
  have := clock.before at_ cb bad
  omega

theorem Prior.before (clock : Bank.Clock H)
    (h : Prior H t i s) (mark : s.mark = some a)
    (ca : Bank.Cell a.offset) (hz : z ∈ work k H.runs t.1) (first : Pulse t z ⟨n,.tick a⟩)
    (g : Prior H t j s') (mark' : s'.mark = some b)
    (cb : Bank.Cell b.offset) (hy : y ∈ work k H.runs t.1) (last : Pulse t y ⟨m,.tick b⟩)
    (lt : n < m) : i < j := by
  obtain ⟨q,qj,at_,_⟩ := g _ mark'
  exact lt_of_le_of_lt (h.until clock mark ca hz first at_ cb hy last lt) qj

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Prior.before
