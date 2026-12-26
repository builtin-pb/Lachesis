import Kernels.MegaMoeEightGpus.StageF
import Kernels.MegaMoeEightGpus.Ctl

/-! # The lines that write the words of the stages -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The lines that write a word of the stages. -/
def stW : List Nat := [201, 203, 205, 207, 209, 211, 213, 215, 217, 219, 221, 223] ++ fullL.map (·.1) ++ emptyL.map (·.1)
/-- The lines among those that reach control words that may write bytes `lo` to `hi`: `L`, besides lines that no thread comes to, the first ones, the epilogue's that give an accumulator back, and line 135 with a lane below 4. -/
def zoneA (lo hi : Nat) (L : List Nat) : Bool := ctl.all fun p => L.any (Nat.beq p) || within restL p || Nat.blt p 24 || (Nat.ble hi 229584 && backL.any (Nat.beq p)) || Nat.beq p 135 || (taps (line p).2).all fun x => !x.wr || awayFrom lo hi p x
/-- And among the signals of copies and of the matrix unit. -/
def zoneB (lo hi : Nat) (L : List Nat) : Bool := (List.range len).all fun p => match line p with
    | (_, .commit a _) => L.any (Nat.beq p) || within restL p || Nat.ble 24 p && (rd (bankAt p) a).any fun t => tryAt p t fun _ _ _ _ v => Nat.blt v (2 ^ 25) && outside lo hi 8 v
    | (_, .cpBulk _ _ _ _ _ (some q) _ _) => L.any (Nat.beq p) || within restL p || Nat.ble 24 p && awayFrom lo hi p ⟨q, 8, false, true⟩
    | _ => true
theorem stW_ok : zoneA 229472 229568 stW = true := by decide +kernel
theorem line135 : line 135 = (none, .mbInit (.disp 111 32 0) (.reg 112)) ∧ isAt 135 (.disp 111 32 0) [] (fun _ r l _ => sa r (229440 + 8 * l)) = true ∧ headOf 135 = 130 ∧ predT 130 = [128] ∧ line 128 = (some (107, true), .bra 130) ∧ look (bankAt 128) 107 = some (.binary (.setp .lt 32 false) (.unary .mov (.var 2)) (.lit 4)) := by decide +kernel
theorem st_far : zoneB 229472 229568 stW = true := by decide +kernel

end Lachesis.MegaMoeEightGpus
