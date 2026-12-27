import Kernels.SparseAttention.MemoryPiece

/-! # Shared bytes for Q, K, V and rotary -/

namespace Lachesis.SparseAttention.Memory
open Front Layout

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i u s c a z b l g w y : Nat} {rot : Bool}

theorem sm_eq (eq : sm a b = sm c z) : a=c ∧ b=z := by cases eq; exact ⟨rfl,rfl⟩

theorem no_rectangle : sm c z ∉ rectangle a b i u := by
  intro hit
  obtain ⟨_,_,_,_,eq⟩ := mem_rectangle.mp hit
  cases eq

theorem no_dst : sm c z ∉ dst a b i := by simp [Layout.dst,sm]

theorem no_bar (lo : 229376 ≤ b) (hi : z < 229376) : sm c z ∉ mb a b := by
  intro hit
  obtain ⟨_,_,eq⟩ := List.mem_map.mp hit
  have := (sm_eq eq).2
  omega

theorem host_ne_high (lo : 0 < z) : Box.hostAt k b ≠ sm c z := by
  unfold Box.hostAt
  cases hx : k.allocLoc 1 b with
  | none => simp [sm,lo.ne]
  | some l =>
    obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte hx
    simp [sm]

theorem keys_byte (hi : i < 18) (hit : sm c z ∈ keys a s i) :
    c = a ∧ ∃ j < 64, ∃ e < 576, ∃ y < 2, z = kv s j e y ∧
      (e < 512 ↔ 2 ≤ i) ∧ (2 ≤ i → e/256 = (i-2)/8) := by
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp hit
  obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
  rw [List.mem_range] at hr hu hy
  obtain ⟨rfl,rfl⟩ := sm_eq eq
  refine ⟨rfl,r%64,by omega,feature (r/64) (16*i+u),feature_lt (by omega) hi hu,y,hy,rfl,?_⟩
  unfold feature;split <;> omega

theorem value_byte (hi : i < 4) (hu : u < 2) (hit : sm c z ∈ vals a s u i) :
    c = a ∧ ∃ j < 64, ∃ e < 512, ∃ y < 2, z = kv s j e y ∧ e/256 = u := by
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp hit
  obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
  rw [List.mem_range] at hr hq hy
  obtain ⟨rfl,rfl⟩ := sm_eq eq
  exact ⟨rfl,16*i+q,by omega,256*u+r,by omega,y,hy,rfl,by omega⟩

theorem bank_byte (hi : i < (Box.Head.q rot).strips)
    (hit : sm c z ∈ (Box.Head.q rot).bank a s i) : c = a ∧
    ∃ j < 64, ∃ e < 576, ∃ y < 2, z = kv s j e y ∧ (e < 512 ↔ rot = false) ∧
      (if rot then (e-512)/32 else e/64) = i := by
  obtain ⟨⟨j,e,y⟩,hi',eq⟩ := List.mem_map.mp hit
  obtain ⟨rfl,rfl⟩ := sm_eq eq
  obtain ⟨hj,he,hy⟩ := Box.mem_indices.mp hi'
  refine ⟨rfl,j,hj,(Box.Head.q rot).col i+e,?_,y,hy,rfl,?_⟩
  all_goals cases rot <;> simp [Box.Head.width,Box.Head.strips,Box.Head.col] at hi he ⊢ <;> omega

theorem landed_byte {q : Nat × Nat × Nat} (hu : u < 4) (hg : g < 4) (hi : i < 8)
    (hq : q ∈ Box.indices 4 64) (eq : sm a (Box.landed s u g i q) = sm c z) :
    c = a ∧ ∃ j < 64, ∃ e < 512, ∃ y < 2, z = kv s j e y ∧
      j/4%4 = u ∧ j/16 = g ∧ e/64 = i := by
  obtain ⟨rfl,rfl⟩ := sm_eq eq
  obtain ⟨hj,he,hy⟩ := Box.mem_indices.mp hq
  refine ⟨rfl,Box.first u g+q.1,?_,64*i+q.2.1,by omega,_,hy,rfl,?_⟩
  all_goals unfold Box.first;omega

theorem rotary_byte (hl : l < 64) (hg : g < 8)
    (hit : sm c z ∈ smBytesAt a (Rotary.offset l g) 16) :
    c = a ∧ 196608 ≤ z ∧ z < 204800 := by
  obtain ⟨u,hu,eq⟩ := List.mem_map.mp hit
  obtain ⟨rfl,rfl⟩ := sm_eq eq
  have low := rotary_range (s := 0) (j := l/8+8*g) (e := 512+8*(l%8)) (y := 0)
    (by omega) (by omega) (by omega) (by decide)
  have := (Rotary.fit hl hg).2
  rw [List.mem_range] at hu
  refine ⟨rfl,?_⟩
  unfold Rotary.offset at *
  omega

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.keys_byte
