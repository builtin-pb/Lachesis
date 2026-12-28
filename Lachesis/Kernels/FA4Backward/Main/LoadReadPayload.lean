import Kernels.FA4Backward.Main.TileFeed
import Kernels.FA4Backward.Main.TileSites

/-! # Byte positions in a TMA payload

Coordinates refer to the whole box, including the rows past the end of
a key sequence. On a live row the source and copy both use the ordinary
row-major offset. On a truncated row the zero-fill list starts at the
first missing row. Shared memory uses the swizzled coordinate in both
cases. -/

namespace Lachesis.Backward.Main.Tile
open Front Setup

set_option maxHeartbeats 1100000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread} {a : Tile}
    {c : Call} {r e y p : Nat} {j : Index}

def serial (j : Index) := 128*j.1 + (2*j.2.1+j.2.2)

def liveRows (a : Tile) (c : Call) :=
  min a.plane.rows ((a.plane.length c - a.row)*(if a.plane.packed then 4 else 1))

theorem live_serial (hj : j ∈ a.indices) :
    a.live c j ↔ serial j < 128*a.liveRows c := by
  obtain ⟨hr,he,hy⟩ := mem_indices.mp hj
  have eq : a.live c j ↔ a.token j.1 < a.plane.length c := by
    exact ⟨of_decide_eq_true,decide_eq_true⟩
  rw [eq]
  by_cases b : a.plane.packed <;>
    simp only [token,serial,liveRows,b,Bool.false_eq_true,↓reduceIte] <;> omega

theorem full_position (hj : j ∈ a.indices) : a.indices[serial j]? = some j := by
  obtain ⟨r,e,y⟩ := j
  obtain ⟨hr,he,hy⟩ := mem_indices.mp hj
  change r < a.plane.rows at hr
  change e < 64 at he
  change y < 2 at hy
  dsimp only [indices,serial]
  rw [List.flatMap_def,flatten_getElem? (n:=128)
      (fun _ hu => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu; simp [List.length_flatMap])
      (by omega : 2*e+y < 128),
    List.getElem?_map,List.getElem?_range hr,Option.map_some,Option.bind_some,
    List.flatMap_def,flatten_getElem? (n:=2)
      (fun _ hu => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu; simp) hy,
    List.getElem?_map,List.getElem?_range he,Option.map_some,Option.bind_some,
    List.getElem?_map,List.getElem?_range hy]
  rfl

theorem position_unique {i : Nat} (pos : a.indices[i]? = some j) : i = serial j := by
  have small := (List.getElem?_eq_some_iff.mp pos).1
  rw [indices_length,credit] at small
  let k : Index := (i/128,i%128/2,i%2)
  have hk : k ∈ a.indices := mem_indices.mpr (by dsimp only [k]; omega)
  have eq : serial k = i := by dsimp only [k,serial]; omega
  have atK := full_position hk
  rw [eq] at atK
  rw [Option.some.inj (pos.symm.trans atK),eq]

private theorem by_rows (a : Tile) (c : Call) :
    a.indices.filter (a.live c) = a.indices.take (128*a.liveRows c) ∧
    (a.indices.filter fun j => !(a.live c j)) = a.indices.drop (128*a.liveRows c) := by
  let n := 128*a.liveRows c
  have start (j) (hj : j ∈ a.indices.take n) : a.live c j := by
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hj
    have bound := (List.getElem?_eq_some_iff.mp hi).1
    rw [List.length_take] at bound
    have lt : i < n := by omega
    rw [List.getElem?_take_of_lt lt] at hi
    exact (live_serial (List.mem_of_getElem? hi)).mpr (by rw [← position_unique hi]; exact lt)
  have end_ (j) (hj : j ∈ a.indices.drop n) : ¬a.live c j := by
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hj
    rw [List.getElem?_drop] at hi
    rw [live_serial (List.mem_of_getElem? hi),← position_unique hi]
    exact Nat.not_lt.mpr (Nat.le_add_right _ _)
  have split : a.indices = a.indices.take n ++ a.indices.drop n := (List.take_append_drop _ _).symm
  constructor
  · conv => lhs; rw [split]
    rw [List.filter_append,List.filter_eq_self.mpr start,List.filter_eq_nil_iff.mpr end_,
      List.append_nil]
  have empty : ((a.indices.take n).filter fun j => !(a.live c j)) = [] :=
    List.filter_eq_nil_iff.mpr fun j hj => by simp [start j hj]
  have keep : ((a.indices.drop n).filter fun j => !(a.live c j)) = a.indices.drop n :=
    List.filter_eq_self.mpr fun j hj => by simp [end_ j hj]
  conv => lhs; rw [split]
  rw [List.filter_append,empty,keep,List.nil_append]

theorem payload (D : Setup S) (t : S.Thread) (p : Nat) (hj : j ∈ a.indices)
    (live : a.live D.c j) :
    (sources D a)[serial j]? = some (host D a j) ∧
    (copied D.c t a p)[serial j]? = some (localAt t p j) := by
  have pos : (a.indices.filter (a.live D.c))[serial j]? = some j := by
    rw [(by_rows a D.c).1,List.getElem?_take_of_lt ((live_serial hj).mp live),full_position hj]
  rw [sources,copied,List.getElem?_map,List.getElem?_map,pos]
  exact ⟨rfl,rfl⟩

theorem fill_position (t : S.Thread) (p : Nat) (hj : j ∈ a.indices)
    (dead : ¬a.live c j) :
    (filled c t a p)[serial j - 128*a.liveRows c]? = some (localAt t p j) := by
  have lt := Nat.le_of_not_lt (mt (live_serial hj).mpr dead)
  rw [filled,(by_rows a c).2,List.getElem?_map,List.getElem?_drop,Nat.add_sub_of_le lt,
    full_position hj]
  rfl

end Lachesis.Backward.Main.Tile
#print axioms Lachesis.Backward.Main.Tile.payload
#print axioms Lachesis.Backward.Main.Tile.fill_position
