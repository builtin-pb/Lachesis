import Kernels.MegaMoeEightGpus.PoolD
import Kernels.MegaMoeEightGpus.PoolVT
import Kernels.MegaMoeEightGpus.OwnPlan
import Kernels.MegaMoeEightGpus.Hpsp

/-! # The epilogue's loads of a row's weight and of its origin: the tables -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp

set_option maxRecDepth 100000

/-- The epilogue's loads of a row's weight, with the rows from the lane's on; and of its origin: with the rows from the lane pair's on, and the word. -/
def wtLd : List (Nat × Nat) := [(3511, 0), (4063, 32), (4611, 64)]
def owLd : List (Nat × Nat × Nat) := [(5227, 0, 0), (5228, 0, 1), (5229, 0, 2), (5241, 8, 0), (5242, 8, 1), (5243, 8, 2), (5255, 16, 0), (5256, 16, 1), (5257, 16, 2), (5269, 24, 0), (5270, 24, 1), (5271, 24, 2),
  (5408, 32, 0), (5409, 32, 1), (5410, 32, 2), (5422, 40, 0), (5423, 40, 1), (5424, 40, 2), (5436, 48, 0), (5437, 48, 1), (5438, 48, 2), (5450, 56, 0), (5451, 56, 1), (5452, 56, 2),
  (5590, 64, 0), (5591, 64, 1), (5592, 64, 2), (5604, 72, 0), (5605, 72, 1), (5606, 72, 2), (5618, 80, 0), (5619, 80, 1), (5620, 80, 2), (5632, 88, 0), (5633, 88, 1), (5634, 88, 2)]

/-- The row of its tile that a lane of the epilogue asks for. -/
def wtRow (w l c : Nat) : Nat := 96 * ((w - 8) / 4) + l + c
def owRow (w l c : Nat) : Nat := 96 * ((w - 8) / 4) + (2 * (w % 4) + l / 16) + c

/-! ## The addresses -/
def half96T : Term := .binary (.mulLo 32) (.binary (.shr 32 false) (.binary (.add 32) (.var 284) (.lit 4294967288)) (.lit 2)) (.lit 96)
def moreT (c : Nat) (x : Term) : Term := bif Nat.beq c 0 then x else .binary (.add 32) x (.lit c)
def wtT (c : Nat) : Term := moreT c (.ternary (.madLo 32) (.binary (.sub 32) (.var 27612) (.binary (.mulLo 32) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.var 27612) (.lit 3435973837)) (.lit 9)) (.lit 640))) (.lit 192) (.binary (.add 32) half96T (.unary .mov (.var 2))))
/-- The row alone, and with its tile. -/
def owRowT (c : Nat) : Term := moreT c (.binary (.add 32) (.binary (.add 32) (.binary (.shl 32) (.binary (.and 32) (.var 284) (.lit 3)) (.lit 1)) (.binary (.shr 32 false) (.unary .mov (.var 2)) (.lit 4))) half96T)
def owT (c : Nat) : Term := .binary (.add 32) (owRowT c) (.binary (.mulLo 32) (.var 27612) (.lit 192))
def rowAtT (x : Term) (n o : Nat) : Term := .disp (.binary (.add 64) (.unary .mov (.var 1036)) (.binary (.mulWide 32 false) x (.lit n))) 64 (o : Int)
def rowLdOk (p : Nat) (T : Term) : Bool := match line p with | (none, .ld .weak (.sp .global) w [_] a) => Nat.beq w 4 && (rd (bankAt p) a).any fun t => sameT t T | _ => false
theorem wt_lines : (wtLd.all fun (p, c) => rowLdOk p (rowAtT (wtT c) 4 1492753152)) = true := by decide +kernel
theorem ow_lines : (owLd.all fun (p, c, w) => rowLdOk p (rowAtT (owT c) 12 (155357952 + 4 * w))) = true := by decide +kernel

/-! ## The ways there -/
/-- A line of a block that is come to by one branch, taken where the kind is less than 3; or behind one, not taken where it is more than 2. -/
def lowKind (p : Nat) : Bool := Nat.blt 3448 (headOf p) && Nat.blt (headOf p) p && Nat.blt p tlen && ((match predT (headOf p) with
  | [b] => (match line b with
    | (some (r, true), .bra q) => Nat.beq q (headOf p) && !Nat.beq (b + 1) q && (look (bankAt b) r).any fun t => sameT t (.binary (.setp .lt 32 false) (.var 27604) (.lit 3))
    | _ => false) && (cutOf (headOf p)).isSome && Nat.blt 3448 b
  | _ => false) || (List.range (p - headOf p)).any fun j => match line (headOf p + j) with
    | (some (r, true), .bra _) => (look (bankAt (headOf p + j)) r).any fun t => sameT t (.binary (.setp .gt 32 false) (.var 27604) (.lit 2))
    | _ => false)
theorem low_kinds : ((wtLd.map (·.1) ++ owLd.map (·.1)).all lowKind) = true := by decide +kernel
theorem ld_paths : (wtLd.all fun x => Nat.ble 3478 x.1 && Nat.blt x.1 5156) = true ∧ (owLd.all fun x => Nat.ble 5218 x.1 && Nat.blt x.1 5763) = true := by decide +kernel
/-- Whoever has an operand in the ring is one of these loads, or stores for a turn. -/
theorem pool_lines : ((askT ++ wipeT).all fun (p, lo, hi) => Nat.ble hi 155357952 || (Nat.ble 165449472 lo && Nat.ble hi 391748352) || Nat.ble 1493244672 lo || pullSt.any (Nat.beq p) || !gwr (line p).2 && (wtLd.any (fun x => Nat.beq x.1 p) || owLd.any fun x => Nat.beq x.1 p)) = true := by decide +kernel

/-! ## The row of an origin is there -/
/-- The load's block is come to from one line `b`; before that, in its block, a branch that is taken when the row is not among the task's was passed; or `b`'s block is come to by a branch taken when it is. -/
def rowGate (p c : Nat) : Bool := Nat.blt (headOf p) p && Nat.blt p tlen && match predT (headOf p) with
  | [b] => Nat.blt 3466 (headOf b) && Nat.blt (headOf b) b && Nat.blt b tlen && (cutOf (headOf p)).isSome && Nat.blt 3466 (headOf p) && (((List.range (b - headOf b)).any fun j => match line (headOf b + j) with
      | (some (r, true), .bra _) => (look (bankAt (headOf b + j)) r).any fun t => sameT t (.binary (.setp .ge 32 false) (owRowT c) (.var 27820))
      | _ => false) || match predT (headOf b) with
        | [a] => (Nat.blt 3466 a && Nat.blt a tlen) && (cutOf (headOf b)).isSome && match line a with
          | (some (r, true), .bra q) => Nat.beq q (headOf b) && !Nat.beq (a + 1) q && (look (bankAt a) r).any fun t => sameT t (.binary (.setp .lt 32 false) (owRowT c) (.var 27820))
          | _ => false
        | _ => false)
  | _ => false
theorem row_gates : (owLd.all fun x => rowGate x.1 x.2.1) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
