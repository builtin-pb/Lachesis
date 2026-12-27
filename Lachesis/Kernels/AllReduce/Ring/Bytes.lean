import Front.Kernel

/-! # Global bytes after mapping the launches' addresses -/

namespace Lachesis.AllReduce

def globalBytes (m off n : Nat) : List (Option Nat × Front.Loc) :=
  (List.range n).map fun j => (none, .heap m (off + j))

namespace globalBytes

@[simp] theorem length (m off n : Nat) : (globalBytes m off n).length = n := by
  simp [globalBytes]

theorem get {m off n j : Nat} (hj : j < n) :
    (globalBytes m off n)[j]? = some (none, .heap m (off+j)) := by
  simp [globalBytes, List.getElem?_range hj]

theorem mem {m off n : Nat} {l : Option Nat × Front.Loc} :
    l ∈ globalBytes m off n ↔ ∃ j < n, l = (none, .heap m (off+j)) := by
  simp [globalBytes, eq_comm]

end globalBytes
end Lachesis.AllReduce
