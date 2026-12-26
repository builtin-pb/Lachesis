import Kernels.MegaMoeEightGpus.CellsX
import Kernels.MegaMoeEightGpus.DataTile

/-! # The multiplies' operands, line by line, and where their descriptors' rows lie -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- A product's rows are of the step's stages, from byte `32 j` of each row on; and it adds to what is there but in a round's first product. -/
def mulOk (x : Nat × Nat × Nat) : Bool := match line x.1 with
  | (none, .mma _ _ _ y _ b _ _ _ en) => ((rd (bankAt x.1) y).any fun t => onTurn x.1 t && tryAt x.1 t fun _ _ _ σ v => Nat.beq v (rowV (120832 + 16384 * ((σ 129442 + x.2.1) % 6)) x.2.2)) &&
      ((rd (bankAt x.1) b).any fun t => onTurn x.1 t && tryAt x.1 t fun _ _ _ σ v => Nat.beq v (rowV (47104 + 12288 * ((σ 129442 + x.2.1) % 6)) x.2.2)) &&
      (Nat.beq x.1 2223 || (rd (bankAt x.1) en).any fun t => tryAt x.1 t fun _ _ _ _ v => !Nat.beq v 0)
  | _ => false
theorem muls_ok : (mulL.all mulOk) = true := by decide +kernel
/-- The scales' cells, by their places in the lists. -/
theorem scA_list : scA.map (fun a => (a / 2 ^ 16, a % 2 ^ 16)) = (List.range 128).map fun r => (r, 392 + r / 32) := by decide +kernel
theorem scB_cell : ∀ p < 4, ∀ j < 192, tmemAt 384 (32 * p + j % 32) (j / 32) / 2 ^ 16 = 32 * p + j % 32 ∧ tmemAt 384 (32 * p + j % 32) (j / 32) % 2 ^ 16 = 384 + j / 32 := by decide +kernel
end Lachesis.MegaMoeEightGpus
