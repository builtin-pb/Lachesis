import Kernels.AllReduce.Contract

/-! # Addresses used by both texts

For an ordinary range, recover the allocation, the bound and the memory number from the same entry of the host's table. This handles both the global and generic windows, including the norm's last store. -/

namespace Lachesis.AllReduce
open Front

variable {C : Calls} {S : Launches}

/-- The bytes as a launch names them. The graph maps the allocation number to the shared memory number. -/
def heapBytes (κ a o k : Nat) : List (Option Nat × Loc) :=
  (List.range k).map fun i => (some κ, .heap a (o+i))

def heapVec (κ a o k m : Nat) : List (List (Option Nat × Loc)) :=
  (List.range m).map fun i => heapBytes κ a (o + i*k) k

structure Region (g : Launched) (a m b n : Nat) : Prop where
  address : (g.ℓ.allocs[a]?).map (fun A => (A.base, A.size)) = some (b,n)
  bound : b + n < 2^64
  memory : g.memory a = m

namespace Launch
variable {κ j r n : Nat} {g : Launched} (h : Launch C κ j r n g)
include h

theorem length : g.ℓ.allocs.length = 14 := by
  simpa [maps, arrs] using congrArg List.length h.held

theorem region (ha : g.ℓ.Admits g.d) {a m b sz : Nat}
    (ht : (maps C j r n)[a]? = some (m,b,sz)) : Region g a m b sz := by
  have eq : (g.ℓ.allocs[a]?).map (fun A => (A.base, A.size)) = some (b,sz) := by
    rw [← List.getElem?_map, h.held, List.getElem?_map, ht]
    rfl
  refine ⟨eq, ?_, h.memories _ _ ht⟩
  obtain ⟨A,hA,e⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ha.below A (List.mem_of_getElem? hA)

theorem buffers_at (ha : g.ℓ.Admits g.d) {q : Nat} (hq : q < 8) :
    Region g q q (C.buffer r q) (3*C.size) := by
  apply h.region ha
  rw [maps, List.getElem?_append_left (by simpa), List.getElem?_map, List.getElem?_eq_getElem
    (by simpa), List.getElem_range]
  rfl

theorem words_at (ha : g.ℓ.Admits g.d) :
    Region g 8 (8+r) (C.place (8+r)) 36 :=
  h.region ha (by rfl)

theorem tensor_at (ha : g.ℓ.Admits g.d) (x : Arr) :
    Region g (9+x.nth) (C.tensor j r x) (C.place (C.tensor j r x)) (x.size n) :=
  h.region ha (by cases x <;> rfl)

end Launch

end Lachesis.AllReduce
