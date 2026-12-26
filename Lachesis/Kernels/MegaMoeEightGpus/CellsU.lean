import Kernels.MegaMoeEightGpus.LoadF
import Kernels.MegaMoeEightGpus.FullT

/-! # The columns that the epilogue's loads and the products name: the tables -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The first row of a load, its warp's group's plus `K`. -/
def rowT4 (K : Nat) : Term :=
  let w := Term.binary (.mulLo 32) (.binary (.shr 32 false) (.binary (.add 32) (.var 284) (.lit 4294967288)) (.lit 2)) (.lit 96)
  bif Nat.beq K 0 then w else bif Nat.blt K 32 then .binary (.or 32) w (.lit K) else .binary (.add 32) w (.lit K)
/-- A load's address: the accumulator of the round's half, the warp's lanes, and the row, or row 0 if the tile has it not; `b`: 16 lanes on. -/
def ldT (K : Nat) (b m : Bool) : Term :=
  let r := Term.ternary .selp (rowT4 K) (.lit 0) (.binary (.setp .lt 32 false) (rowT4 K) (.binary (.and 32) (.binary (.add 32) (.var 27820) (.lit 15)) (.lit 4294967280)))
  let h := Term.ternary (.madLo 32) (.binary (.and 32) (.var 144545) (.lit 1)) (.lit 192) (.binary (.and 32) (.binary (.shl 32) (.var 284) (.lit 21)) (.lit 6291456))
  let s := bif m then Term.binary (.add 32) h r else .binary (.add 32) r h
  bif b then .binary (.or 32) s (.lit 1048576) else s
/-- A load takes the tile's rows from `K` on: sixteen of a first product, eight of a second. -/
def ldOk (p : Nat) : Bool := match line p with
  | (none, .tcLd sh false ds a o h) => decide (sh = .s16x256b) && (Nat.beq ds.length 4 || Nat.beq ds.length 8) && Nat.beq o 0 && Nat.beq h 0 && (rd (bankAt p) a).any fun t => (List.range 12).any fun K => (Nat.beq ds.length 4 || Nat.beq (K % 2) 0) && [true, false].any fun b => [true, false].any fun m => sameT (strip t) (strip (ldT (8 * K) b m))
  | _ => false
theorem lds_ok : (tcL.all ldOk) = true := by decide +kernel
/-- The loads' lines: behind the wait for a full accumulator and its fence, in the epilogue's loop. -/
theorem lds_at : (tcL.all fun p => Nat.ble 3512 p && Nat.blt p 5763 && within World.epL.D p && decide (tab World.epL.lK p = some 0) && (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.ble 8 w) = true := by decide +kernel
/-- And whoever is not at a load or a line of the matrix unit is at none. -/
theorem tm_all : ((List.range len).all fun p => match (line p).2 with | .tcLd .. => tcL.any (Nat.beq p) | .mma .. | .tcCp .. => takeL.any (fun x => Nat.beq x.1 p) || within restL p | _ => true) = true := by decide +kernel
/-- The column of a product: the accumulator of the round's half. -/
theorem prods_ok : (takeL.all fun (p, _) => match line p with
  | (none, .mma _ a _ _ _ _ _ _ _ _) => (rd (bankAt p) a).any fun t => sameT (strip t) (.binary (.mulLo 32) (.binary (.and 32) (.var 129187) (.lit 1)) (.lit 192))
  | (none, .tcCp _ a _ _) => (rd (bankAt p) a).any fun t => bif Nat.beq p 2207 || Nat.beq p 2306 then sameT (strip t) (.ternary .selp (.lit 388) (.lit 384) (.binary (.setp .gt 32 false) (.binary (.and 32) (.binary (.add 32) (.var 16972) (.lit 15)) (.lit 4294967280)) (.lit 128))) else sameT (strip t) (.lit (bif Nat.beq p 2216 || Nat.beq p 2315 then 392 else 384))
  | _ => false) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
