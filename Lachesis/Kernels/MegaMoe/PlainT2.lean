import Kernels.MegaMoe.Rooms
import Kernels.MegaMoe.Free

/-! # Table: where the last part's lines update barriers -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

/-- The operands at which lines update barriers. -/
def mbOps (p : Nat) : List (Src Nat) := match (line p).2 with
  | .arrive _ _ _ a _ _ => [a] | .stAsync _ _ _ q => [q] | .cpBulk _ _ _ _ _ (some q) _ _ => [q] | .commit a _ => [a] | _ => []
/-- Every such address lies among the barriers, from 205,632 to 205,936. -/
def mbOk (p : Nat) : Bool := [2983, 4623, 4950, 5340].any (Nat.beq p) || (mbOps p).all fun q => Nat.ble 24 p && (rd (bankAt p) q).any fun t => tryAt p t fun _ _ _ _ v => Nat.ble 206656 (v % 2 ^ 24) && Nat.ble (v % 2 ^ 24 + 8) 206960
theorem mbs9 : ((List.range' 5500 60).all mbOk) = true := by decide +kernel
theorem mbs10 : ((List.range' 5560 370).all mbOk) = true := by decide +kernel
/-- The lines, by what they record: sizes are not 0, and no line has another kind. -/
def formOk : Instr Nat → Bool
  | .ld _ _ n _ _ | .st _ _ n _ _ | .atom _ _ n .. | .red _ _ n .. | .spin _ _ n .. | .stAsync n .. | .stmatrix n .. => Nat.ble 1 n
  | .arrive _ (.sp .shared) .. | .arrive _ .cluster .. | .cpBulk _ _ _ _ _ _ none false | .bar _ _ .sync | .commit _ (some _) | .tcLd _ false .. => true
  | .alu .. | .approx .. | .unpack .. | .policy .. | .bra .. | .fence .. | .mbInit .. | .waitLoop .. | .cluArrive .. | .cluWait | .barWarp .. | .shfl .. | .vote .. | .redux .. | .elect .. | .mapa .. | .groupCommit .. | .asyncWait .. | .tcWait .. | .setmaxnreg | .exit | .trap | .mma .. | .tcCp .. | .alloc .. | .dealloc .. | .prefetchMap .. => true
  | _ => false
theorem forms_ok : ((List.range len).all fun p => formOk (line p).2) = true := by decide +kernel
end Lachesis.MegaMoe
