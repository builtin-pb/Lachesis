import Kernels.MegaMoeEightGpus.Ranges
import Kernels.MegaMoeEightGpus.Loops
import Kernels.MegaMoeEightGpus.Clear
import Kernels.MegaMoeEightGpus.Hpsp

/-! # Where each line stores: the table

For a line that writes global memory by an operand, whatever its thread was told: whether in the rank's own buffer (1) or in some rank's (4), and between which offsets. The rest are lines of loops and a few whose address rests on two numbers together. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Iv

set_option maxRecDepth 100000

def putL : List (Nat × Nat × Nat × Nat) := [(332, 1, 768, 3840), (355, 4, 17152, 20224), (362, 4, 33536, 33920), (368, 1, 1792, 3840), (392, 4, 17152, 20224), (399, 4, 33536, 33920), (405, 1, 2816, 3840), (429, 4, 17152, 20224), (436, 4, 33536, 33920), (480, 4, 21140224, 47682304), (709, 1, 1272552192, 1395497728), (721, 1, 1398381312, 1521326848), (743, 1, 1492753152, 1493244672), (746, 1, 155357952, 165449464), (747, 1, 155357956, 165449468), (748, 1, 155357960, 165449472), (776, 1, 37632, 40192), (791, 1, 768, 3840), (794, 1, 1792, 3840), (797, 1, 2816, 3840), (808, 1, 36, 40), (809, 1, 28, 32), (810, 1, 52, 56), (811, 1, 44, 48), (812, 1, 40, 44), (813, 1, 32, 36), (814, 1, 56, 60), (815, 1, 48, 52), (1041, 1, 17152, 21248), (1049, 1, 0, 4), (1072, 4, 20, 28), (1080, 1, 16, 20), (1149, 1, 44, 52), (1173, 1, 44, 52), (2651, 1, 52, 60), (2676, 1, 52, 60), (2807, 1, 28, 36), (2833, 1, 28, 36), (2952, 1, 36, 44), (2979, 1, 36, 44), (3144, 1, 52, 60), (3172, 1, 52, 60), (5183, 1, 8426240, 8431360), (5186, 1, 4231936, 4234496), (5205, 1, 16814848, 16817408), (5341, 4, 1965103872, 3699186432), (5359, 4, 1965103872, 3699186432), (5377, 4, 1965103872, 3699186432), (5394, 4, 1965103872, 3699186432), (5522, 4, 1965103872, 3699186432), (5540, 4, 1965103872, 3699186432), (5558, 4, 1965103872, 3699186432), (5576, 4, 1965103872, 3699186432), (5708, 4, 1965103872, 3699186432), (5726, 4, 1965103872, 3699186432), (5744, 4, 1965103872, 3699186432), (5762, 4, 1965103872, 3699186432), (5783, 1, 4, 8), (5799, 4, 128, 192)]
/-- What the parameters tell, and two constants. -/
def textG : List (Nat × Iv) := owed.filter fun x => !loads.any fun y => Nat.beq y.1 x.1
/-- The numbers that the table stands on: besides these a place's tile in the ring and its column, a task's tile as a word, its slice. -/
def putG : List (Nat × Iv) := [(5292, ⟨0, 0, 639, 1, 0⟩), (5692, ⟨0, 0, 262143, 1, 0⟩), (27612, ⟨0, 0, 4294967295, 1, 0⟩), (27676, ⟨0, 0, 27, 1, 0⟩)] ++ textG
def putOk (x : Nat × Nat × Nat × Nat) : Bool := Nat.ble 118 x.1 && (Nat.beq x.2.1 1 || Nat.beq x.2.1 4) && (gtaps (line x.1).2).all fun y => Nat.ble y.2 x.2.2.2 && (rd (bankAt x.1) y.1).any fun t => (rngAt putG x.1 [] t).any (·.le ⟨x.2.1, x.2.2.1, x.2.2.2 - y.2, 1, 0⟩)
theorem puts_ok : (putL.all putOk) = true := by decide +kernel
/-- The lines shown by hand. -/
def handL : List Nat := [858, 873, 3273, 4055, 4589, 5141, 5176, 821] ++ clears.map (·.1) ++ rowLs.map (·.1) ++ [6376, 6383, 6390, 6398, 6406, 6414, 6422, 6430, 6438, 6446, 6454, 6462, 6470, 6478]
theorem writers_all : ((List.range len).all fun p => !gwr (line p).2 || putL.any (fun x => Nat.beq x.1 p) || handL.any (Nat.beq p)) = true := by decide +kernel
theorem ring_ok : (match raw 649 with | some t => (rngAt [] 649 [] t).any (·.le ⟨0, 0, 639, 1, 0⟩) | none => false) = true ∧ (match raw 699 with | some t => (rngAt [(5292, ⟨0, 0, 639, 1, 0⟩)] 699 [] t).any (·.le ⟨0, 0, 262143, 1, 0⟩) | none => false) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
