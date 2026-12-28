import Kernels.FA4SplitContext.MatrixOperands
import Kernels.FA4SplitContext.CopyStrips

/-! # The two bytes of one packed matrix element

The swizzle is shared by all three maps. V uses the transposed operand
layout, so the output column chooses its strip. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front
open Dispatch (Location)
variable {x u d r k y m j : Nat}

private theorem byte (off : Nat → Nat → Nat → Nat) (hr : r < m) (hk : k<16) (hy : y<2) :
    (operand x m off)[2*(16*r+k)+y]? =
      some (some 1,.byte "__dynamic_shmem__0" (some (x,none)) (off r k y)) := by
  rw [operand,show 2*(16*r+k)+y=32*r+(2*k+y) by omega,
    List.flatMap_def,flatten_getElem? (n:=32) (by
      intro z mem
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      simp only [List.length_flatMap,Function.comp_def,List.length_map,List.length_range,
        List.map_const',List.sum_replicate_nat]
      try rfl) (by omega),List.getElem?_map,List.getElem?_range hr,Option.map_some,Option.bind_some,
    List.flatMap_def,flatten_getElem? (n:=2) (by
      intro z mem
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      simp) hy]
  simp [List.getElem?_range,hk,hy]

theorem query_byte (u : Nat) (hr : r<128) (hk : k<16) (hy : y<2) :
    (qBytes x u d)[2*(16*r+k)+y]? =
      some (Strip.toByte x (Loader.query u (d/4)) (r,(16*d+k)%64,y)) := by
  rw [qBytes,byte _ hr hk hy]
  have eq : (16*d+k)/64=d/4 := by omega
  simp only [atByte,queries,Strip.toByte,Strip.dst,Loader.query,eq]
  try rfl

theorem key_byte (j : Nat) (hr : r<64) (hk : k<16) (hy : y<2) :
    (kBytes x (j%4) d)[2*(16*r+k)+y]? =
      some (Strip.toByte x (Loader.slice j (d/4)) (r,(16*d+k)%64,y)) := by
  rw [kBytes,byte _ hr hk hy]
  have eq : (16*d+k)/64=d/4 := by omega
  simp only [atByte,buffer,Strip.toByte,Strip.dst,Loader.slice,eq]
  try rfl

theorem value_byte (j : Nat) (hr : r<128) (hk : k<16) (hy : y<2) :
    (vBytes x (j%4) d)[2*(16*r+k)+y]? =
      some (Strip.toByte x (Loader.slice j (r/64)) (16*d+k,r%64,y)) := by
  rw [vBytes,byte _ hr hk hy]
  simp only [atByte,buffer,Strip.toByte,Strip.dst,Loader.slice]
  try rfl

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.value_byte
