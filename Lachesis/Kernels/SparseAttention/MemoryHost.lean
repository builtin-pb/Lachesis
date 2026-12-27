import Kernels.SparseAttention.MemoryBasic

/-! # Global loads really use allocations

The fallback location of hostAt must never appear here, since it
aliases the very first key or output byte. -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded} {a w n i r : Nat} {q : Tree} {P : Sites} {s : Cursor}

theorem Clean.words (h : Setup k d) (which : Arr) (ha : which.addr k ≤ a)
    (hb : a+w*n ≤ which.addr k + which.size k) {ls : List Loc}
    (hl : ls ∈ wordsAt k a w n) : Clean ls := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  intro l hl
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
  rw [List.mem_range] at hj hi
  have low := Nat.mul_le_mul_left w hj
  rw [Nat.mul_succ,Nat.mul_comm w j] at low
  have good := Box.buffer h (h.host.buffers which) (a := a+j*w+i) (by omega)
  obtain ⟨_,_,_,_,_,eq⟩ := allocLoc_byte good
  rw [eq]
  simp [Safe,sm]

namespace Checks

theorem nc {xs : Nat → Nat} (h : Setup k d) (which : Arr)
    (ha : which.addr k ≤ a) (hb : a+w*n ≤ which.addr k + which.size k)
    (more : Checks P s q) : Checks P s (Tree.nc w (wordsAt k a w n) xs q) := by
  refine same rfl ?_ (fun _ _ => more)
  rintro m u v _ rfl
  refine ⟨⟨?_,by simp,by simp⟩,?_⟩
  · intro st hst y hy
    obtain rfl := List.mem_singleton.mp hst
    obtain ⟨⟨fp,j⟩,hj,eq⟩ := List.mem_map.mp hy
    cases eq
    exact Clean.words h which ha hb (List.fst_mem_of_mem_zipIdx hj)
  · generalize wordsAt k a w n = ls
    cases ls <;> rfl

theorem count (h : Setup k d) (hr : r < rows k) (more : Checks P s q) :
    Checks P s (Tree.length k r q) :=
  nc h .len (by omega) (by simp only [Arr.size]; omega) more

theorem slots (h : Setup k d) (hr : r < rows k) (hi : i+n ≤ 2048) (more : Checks P s q) :
    Checks P s (Tree.slots k r i n q) :=
  nc h .ids (by omega) (by simp only [Arr.size]; omega) more

theorem pairs (h : Setup k d) (hr : r < rows k) (hi : i+8 ≤ 2048) (more : Checks P s q) :
    Checks P s (Tree.pairs k r i q) :=
  nc h .ids (by omega) (by simp only [Arr.size]; omega) more

end Checks
end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Checks.pairs
