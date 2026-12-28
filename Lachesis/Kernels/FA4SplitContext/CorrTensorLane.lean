import Kernels.FA4SplitContext.TileEntry
import Proofs.Kit.Matrix.Cells
import Proofs.Kit.Rename

/-! # The 32x32b address and the lane's physical cells -/
namespace Lachesis.FA4SplitContext.Tile
open Front

def tensorAddr (tid a : Nat) := 2^16 * (32 * (tid/32%4)) + a

def rowCells (x tid a n : Nat) :=
  (List.range n).map fun j => (some 1,Loc.cell x (tid%128) (a+j))

variable {S : Launches} {t : S.Thread} {a n : Nat}

theorem addr_fits {tid : Nat} (ha : a ≤ 512) : tensorAddr tid a < 2^32 := by
  unfold tensorAddr
  omega

theorem tensorCells (ht : t.1.val = 1) (room : a+n ≤ 512) :
    (S.prog.env t).tcCells .s32x32b false n (tensorAddr t.2.2.val a) 0 =
      some (rowCells t.2.1.val t.2.2.val a n) := by
  have loc : (Launches.late S.launches[t.1] ((Launches.own S.launches[t.1]).env t.2)).tcCells
      .s32x32b false n (tensorAddr t.2.2.val a) 0 =
      some ((List.range n).map fun j => Loc.cell t.2.1.val (t.2.2.val%128) (a+j)) := by
    rw [Launches.late]
    split <;> exact locate_lane S.launches[t.1].ℓ S.launches[t.1].d _ _ _ room
  rw [Launches.env_own, Rename.tcCells, loc]
  simp only [Option.map_some,List.map_map,Function.comp_def,ht,rowCells]

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.tensorCells
