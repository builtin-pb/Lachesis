import Kernels.FA4Backward.Main.TileStep
import Kernels.FA4Backward.Initial

/-! # What a tile puts in the multiplier's shared memory

The same swizzled offset identifies a byte in a copy's write, its
zero fill, or the later MMA read. The index through the source and
destination lists remains the same even if TMA omits source rows.
Use the launch byte map and the host's packed words in `input`.
-/

namespace Lachesis.Backward.Main.Tile
open Front Setup Exec
open FA4Causal (sm sm_inj hostAt)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {S : Launches} {D : Setup S} {t : S.Thread} {a : Tile} {c : Call}
  {p x i : Nat} {j k : Index} {l : Place}

theorem footprint :
    l ∈ copied c t a p ∨ l ∈ filled c t a p ↔ l ∈ sharedBytes (block t) p a.credit := by
  constructor
  · intro mem
    have hd : ∃ j ∈ a.indices, localAt t p j = l := by
      rcases mem with m|m <;> obtain ⟨j,hj,eq⟩ := List.mem_map.mp m <;>
        exact ⟨j,(List.mem_filter.mp hj).1,eq⟩
    obtain ⟨j,hj,eq⟩ := hd
    exact mem_sharedBytes.mpr ⟨_,offset_lt hj,eq⟩
  intro mem
  obtain ⟨i,hi,rfl⟩ := mem_sharedBytes.mp mem
  obtain ⟨j,hj,rfl⟩ := offset_onto hi
  cases hz : a.live c j with
  | true => exact .inl (List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨hj,hz⟩,rfl⟩)
  | false => exact .inr (List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨hj,by simp [hz]⟩,rfl⟩)

theorem apart (m : l ∈ copied c t a p) (n : l ∈ filled c t a p) : False := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
  obtain ⟨k,hk,eq⟩ := List.mem_map.mp n
  obtain ⟨hj,yes⟩ := List.mem_filter.mp hj
  obtain ⟨hk,no⟩ := List.mem_filter.mp hk
  obtain rfl := offset_inj hk hj (Nat.add_left_cancel (sm_inj (Prod.mk.inj eq).2))
  simp [yes] at no

theorem matched (D : Setup S) (t : S.Thread) (p : Nat) (hj : j ∈ a.indices)
    (live : a.live D.c j) :
    ∃ i : Nat, (sources D a)[i]? = some (host D a j) ∧
      (copied D.c t a p)[i]? = some (localAt t p j) := by
  have mem : j ∈ a.indices.filter (a.live D.c) := List.mem_filter.mpr ⟨hj,live⟩
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨i,by rw [sources,List.getElem?_map,hi]; rfl,
    by rw [copied,List.getElem?_map,hi]; rfl⟩

theorem padded (t : S.Thread) (p : Nat) (hj : j ∈ a.indices)
    (no : ¬a.live c j) : localAt t p j ∈ filled c t a p :=
  List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨hj,by simp [no]⟩,rfl⟩

local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host

theorem local_byte (t : S.Thread) (p : Nat) (j : Index) :
    (I).byte (localAt t p j) = localAt t p j :=
  Launches.byte_own (by simp [FA4Causal.sm_eq])

theorem Plane.input (z : Plane) : z.buf.input = true := by cases z <;> rfl

theorem Valid.mapped (v : a.Valid D.c) (hj : j ∈ a.indices) (hl : a.live D.c j) :
    (I).byte (host D a j) = (none,hostAt D.A.ℓ (a.address D.c j)) := by
  have same : D.M.memory = id := (D.inv.common D.M (by simp)).2.2.2.1
  have second : S.launches[1]? = some D.M := by rw [D.ls]; rfl
  have loc := v.location (D:=D) hj hl
  obtain ⟨i,A,hA,lo,hi,eq⟩ := allocLoc_byte loc
  unfold host
  rw [eq,Launches.byte_heap second,same]
  rfl

/-- Each source byte has an allocation index, byte offset and
initialized host value. Applies also to histories of a prefix. -/
theorem Valid.initialized (v : a.Valid D.c) (mem : l ∈ (sources D a).map (I).byte) :
    ∃ j ∈ a.indices, a.live D.c j ∧
      D.Access a.plane.buf (a.address D.c j) 1 ∧
      D.A.ℓ.allocLoc 1 (a.address D.c j) = some l.2 ∧ l.1 = none ∧
      S.prog.init l ≠ .leftover := by
  obtain ⟨_,hs,rfl⟩ := List.mem_map.mp mem
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
  obtain ⟨hj,hl⟩ := List.mem_filter.mp hj
  have access := v.access (D:=D) hj hl
  have loc := v.location (D:=D) hj hl
  rw [v.mapped (D:=D) hj hl]
  refine ⟨j,hj,hl,access,loc,rfl,?_⟩
  let x := a.plane.buf
  let addr := a.address D.c j
  have lo : D.c.base x ≤ addr := access.lo
  have up : addr+1 ≤ D.c.base x + D.c.bytes x := access.hi
  refine D.inv.input_written D.ls D.adm (x:=x) a.plane.input
    (o:=addr-D.c.base x) (n:=1) (ls:=[hostAt D.A.ℓ addr])
    (by omega) ?_ (.head _)
  rw [Nat.add_sub_of_le lo]
  simp [bytesAt,List.range_one,List.mapM_cons,addr,loc]

end Lachesis.Backward.Main.Tile
#print axioms Lachesis.Backward.Main.Tile.Valid.initialized
