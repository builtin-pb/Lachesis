import Kernels.SpeculativeTree.BufferWord
import Kernels.SpeculativeTree.Sizes

/-! # The sampled launch in the driver's address range

Move the fourteen views and their allocations together. The model reads
the same initial bytes, including the walk coins and the last short chunk. -/

namespace Lachesis.SpeculativeTree
open Front

namespace Driver

def address (p : Nat) := 2^46+p
def alloc (A : Alloc) := { A with base := address A.base }
def batch (x : Batch) := { x with ptr := fun a => address (x.ptr a) }
def launch (g : Launched) (args : List Nat) :=
  { g with ℓ := { g.ℓ with allocs := g.ℓ.allocs.map alloc, args } }

variable {k l : KLaunch} {x : Batch} {a : Tensor} {p n w : Nat}

private theorem holds (h : l.allocs = k.allocs.map alloc) (hp : k.Holds p n w) :
    l.Holds (address p) n w := by
  obtain ⟨A,m,lo,hi,hw⟩ := hp
  refine ⟨alloc A,h ▸ List.mem_map_of_mem m,Nat.add_le_add_left lo _,?_,?_⟩
  · simp only [address,alloc,Nat.add_assoc,Nat.add_le_add_iff_left,hi]
  · simpa only [address,alloc,Nat.add_sub_add_left] using hw

private theorem at_index (h : l.allocs = k.allocs.map alloc) {i : Nat}
    (hp : k.Holds (x.addr a i) n w) : l.Holds ((batch x).addr a i) n w := by
  simpa only [batch,Batch.addr,address,Nat.add_assoc] using holds h hp

private theorem link (h : l.allocs = k.allocs.map alloc) {b : Nat} {js : List Nat}
    (hp : x.Links k b p js) : (batch x).Links l b (address p) js := by
  induction js generalizing p with
  | nil => exact holds h hp
  | cons j js ih =>
    refine ⟨holds h hp.1,?_⟩
    simpa only [batch,Batch.addr,Batch.row,address,Nat.add_assoc] using ih hp.2

variable {d : KDecoded}

private theorem word (h : l.allocs = k.allocs.map alloc) (hx : x.Inputs k)
    (hk : k.Admits d) (hl : l.Admits d) (ha : a ∈ [Tensor.target,.coins,.finalCoin])
    (hw : a.width = 4) {i : Nat} (hi : i < x.length a) :
    k.word (x.addr a i) = l.word ((batch x).addr a i) := by
  have bounds : x.addr a i + 4 ≤ x.ptr a + x.bytes a := by
    rw [Batch.addr,Batch.bytes,hw]
    omega
  obtain ⟨read,lt⟩ := written_word hk (hx.written a ha) (Nat.le_add_right ..) bounds
  exact (Nat.mod_eq_of_lt lt).symm.trans (word_of_holds hl (at_index h read))

theorem input (hk : k.Admits d) (hl : l.Admits d) (h : l.allocs = k.allocs.map alloc) (hx : x.Inputs k) :
    (batch x).Inputs l where
  batch := hx.batch
  width := hx.width
  depth := hx.depth
  thresholds := hx.thresholds
  buffers := by
    intro a
    obtain ⟨_,div,A,m,lo,hi⟩ := hx.buffers a
    refine ⟨Nat.ne_of_gt (Nat.add_pos_left (by decide : 0 < 2^46) _),
      dvd_add (by cases a <;> decide) div,alloc A,h ▸ List.mem_map_of_mem m,
      Nat.add_le_add_left lo _,?_⟩
    change 2^46+x.ptr a + x.bytes a ≤ 2^46+A.base+A.size
    rw [Nat.add_assoc,Nat.add_assoc,Nat.add_le_add_iff_left]
    exact hi
  vectors := ⟨dvd_add (by decide) hx.vectors.1,dvd_add (by decide) hx.vectors.2⟩
  separate := by
    intro a b ne
    change Apart (address (x.ptr a)) (x.bytes a) (address (x.ptr b)) (x.bytes b)
    simpa only [Apart,address,Nat.add_assoc,Nat.add_le_add_iff_left] using hx.separate a b ne
  cache := by
    rw [h,←List.map_take,List.map_map]
    have eq := congrArg (List.map (fun p : Nat × Nat => (address p.1,p.2))) hx.cache
    rw [List.map_map] at eq
    exact eq
  written := by
    intro a ha
    obtain ⟨A,m,lo,hi,hw⟩ := hx.written a ha
    refine ⟨alloc A,h ▸ List.mem_map_of_mem m,Nat.add_le_add_left lo _,?_,?_⟩
    · change 2^46+x.ptr a + x.bytes a ≤ 2^46+A.base+A.size
      rw [Nat.add_assoc,Nat.add_assoc,Nat.add_le_add_iff_left]
      exact hi
    · intro i hi
      change (A.init (2^46+x.ptr a-(2^46+A.base)+i)).isSome
      rw [Nat.add_sub_add_left]
      exact hw i hi
  target b hb i hi z hz :=
    (hx.target b hb i hi z hz).trans
      (word h hx hk hl (by simp) rfl (Batch.cell_lt hb hi hz))
  zero i hi := at_index h (hx.zero i hi)
  predict i hi := at_index h (hx.predict i hi)
  path i hi := at_index h (hx.path i hi)
  trees := hx.trees
  indices i hi := at_index h (hx.indices i hi)
  children b hb p hp := by
    simpa only [batch,Batch.addr,Batch.row,address,Nat.add_assoc] using link h (hx.children b hb p hp)
  labels b hb p hp i hi := at_index h (hx.labels b hb p hp i hi)
  coins b hb i hi :=
    (hx.coins b hb i hi).trans
      (word h hx hk hl (by simp) rfl (Batch.row_lt hb hi))
  finalCoin b hb :=
    (hx.finalCoin b hb).trans (word h hx hk hl (by simp) rfl hb)

end Driver
end Lachesis.SpeculativeTree
