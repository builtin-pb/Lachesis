import Kernels.MegaMoe.EpiR

/-! # The epilogue's shared memory: every byte has one that stores it -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The kinds of a task of the second matrix. -/
def two (kd : Nat) : Bool := Nat.beq kd 4 || Nat.beq kd 6
/-- The half to which a byte belongs in a task of the first matrix, or of the second. -/
def halfOf (b : Bool) (o : Nat) : Nat := bif b then (o - 17408) / 10240 else bif Nat.blt o 27648 then (o - 17408) / 5120 else bif Nat.blt o 37888 then (o - 27648) / 80 else ((o - 203008) / 160 - 8) / 4
/-- **Who stores a byte in a round**: the kind of its line and its number, the warp, the lane, and which of its accesses. -/
def who (b : Bool) (o : Nat) : Nat × Nat × Nat × Nat × Nat :=
  bif b then let y := o - 17408; let g := y / 10240; let z := y % 10240; let hi := z / 5120; let v := z % 5120; let c := v % 1024 / 128; let m := (v % 128 / 16) ^^^ c
    (6, v / 1024, 8 + 4 * g + 2 * hi + m / 4, 4 * (v % 16 / 2) + c / 2, 2 * (m % 4) + c % 2)
  else bif Nat.blt o 27648 then let y := o - 17408; let g := y / 5120; let z := y % 5120; let q := z % 512 / 64
    (5, z / 512, 8 + 4 * g + ((z % 64 / 16) ^^^ (q / 2)), 4 * (z % 16 % 8) + q / 2, 2 * (z % 16 / 8) + q % 2)
  else bif Nat.blt o 37888 then let y := o - 27648; let g := y / 80; let z := y % 80
    (2, 2 * (z / 16) + z % 4 / 2, 8 + 4 * g + 2 * (z % 2), z % 16 / 4, 0)
  else let y := o - 203008; let z := y % 160
    (0, z / 32, y / 160, z % 32 / 8, z % 8 / 4)

/-- The numbers of a kind's lines. -/
def lns (kd : Nat) : Nat := [5, 5, 10, 1, 5, 10, 5, 2].getD kd 0
def storeOk (kd : Nat) : Bool := (List.range (lns kd)).all fun r => (List.range 8).all fun w => (List.range 32).all fun l => !comes kd (8 + w) l || (List.range (num kd)).all fun n => (List.range (wid kd)).all fun j =>
  let o := plc kd r (8 + w) l 0 n + j
  decide (who (two kd) o = (kd, r, 8 + w, l, n)) && Nat.beq (halfOf (two kd) o) (w / 4) && (Nat.ble 17408 o && Nat.blt o 37888 || Nat.ble 204288 o && Nat.blt o 205568)
theorem stores0 : storeOk 0 = true := by decide +kernel
theorem stores2 : storeOk 2 = true := by decide +kernel
theorem stores5 : storeOk 5 = true := by decide +kernel
/-- The byte is one of the access that `who` names. -/
def filled (b : Bool) (o : Nat) : Bool := match who b o with
  | (kd, r, w, l, n) => Nat.ble (plc kd r w l 0 n) o && Nat.blt o (plc kd r w l 0 n + wid kd) && Nat.blt r (lns kd) && Nat.ble 8 w && Nat.blt w 16 && Nat.blt l 32 && Nat.blt n (num kd) && comes kd w l && puts kd && Bool.beq (two kd) b && Nat.beq ((w - 8) / 4) (halfOf b o)
theorem filled1 : ((List.range 10240).all fun j => filled false (17408 + j)) = true := by decide +kernel
theorem filled3 : ((List.range 160).all fun j => filled false (27648 + j)) = true ∧ ((List.range 1280).all fun j => filled false (204288 + j)) = true := by decide +kernel
/-- Where loads read. -/
def loadOk (kd X : Nat) : Bool := (List.range (lns kd)).all fun r => (List.range 8).all fun w => (List.range 32).all fun l => (List.range X).all fun x => (List.range (num kd)).all fun n => (List.range (wid kd)).all fun j =>
  let o := plc kd r (8 + w) l x n + j
  Nat.beq (halfOf (two kd) o) (w / 4) && Nat.beq (who (two kd) o).1 (bif Nat.beq kd 1 then 0 else bif Nat.beq kd 3 then 2 else 6) && (Nat.beq kd 3 || Nat.beq (who (two kd) o).2.1 r) && (bif Nat.beq kd 1 then Nat.ble 204288 o && Nat.blt o 205568 else bif Nat.beq kd 3 then Nat.ble 27648 o && Nat.blt o 27808 else Nat.ble 17408 o && Nat.blt o 37888)
theorem loads1 : loadOk 1 1 = true := by decide +kernel
theorem loads3 : ((List.range 8).all fun w => (List.range 40).all fun x => (List.range 2).all fun j => let o := plc 3 0 (8 + w) 0 x 0 + j; Nat.beq (halfOf false o) (w / 4) && Nat.beq (who false o).1 2 && Nat.ble 27648 o && Nat.blt o 27808) = true := by decide +kernel
/-- Each store of a round has its line, one. -/
def lineOf (kd r a : Nat) : Bool := useL.any fun x => Nat.beq x.2.1 kd && Nat.beq x.2.2 r && decide (tab segT x.1 = some (a : Int))
theorem lines_all : ([0, 2, 4].all fun a => (List.range 5).all fun r => lineOf 0 r a && lineOf 6 r a) = true ∧ ([1, 3, 5].all fun a => (List.range 10).all fun r => lineOf 2 r a && (!Nat.beq (r / 5) (a / 2 % 2) || lineOf 5 r a)) = true := by decide +kernel
theorem lines_one : (useL.all fun x => useL.all fun y => !(puts x.2.1 && Nat.beq x.2.1 y.2.1 && Nat.beq x.2.2 y.2.2 && decide (tab segT x.1 = tab segT y.1)) || Nat.beq x.1 y.1) = true := by decide +kernel
theorem uses_num : (useL.all fun x => Nat.blt x.2.2 (lns x.2.1) && Nat.blt x.2.1 8) = true := by decide +kernel
/-- A line has one kind and one number. -/
theorem uses_one : (useL.all fun x => useL.all fun y => !(Nat.beq x.1 y.1) || decide (x = y)) = true := by decide +kernel

end Lachesis.MegaMoe.Epi
