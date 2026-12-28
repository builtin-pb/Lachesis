import Kernels.FA4SplitContext.MatrixStep
import Kernels.FA4Causal.Reckon
import Proofs.Kit.Realizable.Values

/-! # Packed cells of an unmasked product

The score and value operations have different column counts. Both
put a logical row on its own lane and return all its columns. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Exec Prepare
open FA4Causal (Dots tcKey)
open Dispatch (Location Record)
variable {tm ac : Bool} {col n av bv row m A B C : Nat}

private theorem grid :
    (op tm ac col n av bv).cells 1 0 =
      (List.range 128).flatMap fun r => (List.range n).map (r,·) := by
  have enable : ∀ l, (op tm ac col n av bv).on 0 l = true :=
    fun l => by simp [Mma.on,op]
  simp only [Mma.cells,enable,List.filter_true,Nat.div_one]
  try rfl

theorem index_cell (hr : row<128) (hm : m<n) :
    ((op tm ac col n av bv).cells 1 0)[n*row+m]?=some (row,m) := by
  rw [grid,List.flatMap_def,flatten_getElem? (n:=n) (by
    intro z h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    simp) hm]
  simp [List.getElem?_range,hr,hm]

def packedValue (outs : List (Option Nat)) (pick : Nat → Nat) :=
  (outs.zipIdx.map fun (w,i) => w.getD (pick i) % 2^32).foldr (fun w c => w+2^32*c) 0

private theorem short (os : List (Option Nat)) (pick : Nat → Nat) :
    ∀ w ∈ os.zipIdx.map (fun (w,i) => w.getD (pick i) % 2^32), w < 2^32 := by
  intro w mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact Nat.mod_lt _ (by decide)

theorem packedValue_lt (f) (vs : List Val) (pick : Nat → Nat) :
    packedValue ((op tm ac col n av bv).outs f vs) pick < 2^(32*(128*n)) := by
  have len : ((op tm ac col n av bv).outs f vs).length=128*n := by
    rw [Mma.outs,List.length_map,List.length_zipIdx,grid]
    simp only [List.length_flatMap,Function.comp_def,List.length_map,List.length_range,
      List.map_const',List.sum_replicate_nat]
  have lt := Realizable.pack_lt 32 _ (short ((op tm ac col n av bv).outs f vs) pick)
  rwa [List.length_map,List.length_zipIdx,len] at lt

theorem packedValue_cell {z : Mma} {f} (hf : z.arith Env.b300=some f) {vs : List Val}
    {i w : Nat} (pick : Nat → Nat) (hw : (z.outs f vs)[i]?=some (some w)) :
    Lachesis.bits (packedValue (z.outs f vs) pick) (32*i) 32 = w := by
  refine bits_pack _ (short _ pick) i w ?_
  have bound := Mma.word_of_out hf (List.mem_of_getElem? hw)
  simp [List.getElem?_map,List.getElem?_zipIdx,hw,Nat.mod_eq_of_lt bound]
  exact bound

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.packedValue_lt
