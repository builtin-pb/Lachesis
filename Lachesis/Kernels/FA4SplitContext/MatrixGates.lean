import Kernels.FA4SplitContext.CorrRegisters
import Kernels.FA4SplitContext.MatrixMatched

/-! # The final tensor loads all test the same length

Carry the result of the test until the branch, then carry its
fallthrough to the load. The length register is preserved in
both cases. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Prepare Combine.Control
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {pc : Nat}
  {ds : List Reg} {src : Src Reg} {op : Instr Reg}

open Corr.Fix (guardKey vecPC)

def gatePC (u j : Nat) := vecPC u j - (if u+j=0 then 1 else 2)
def cmpPC (u j : Nat) := if j=0 then 4047+592*u else vecPC u (j-1)+9

def watch (pc : Nat) : Nat :=
  if Nat.ble 4048 pc && Nat.ble pc 5032 then
    let u := if Nat.blt pc 4600 then 0 else 1
    (((List.range 16).find? fun j =>
       Nat.blt (cmpPC u j) pc && Nat.ble pc (gatePC u j)).map (guardKey u)).getD 0
  else 0

def insideGate (pc : Nat) : Bool :=
  if Nat.ble 4055 pc && Nat.ble pc 5032 then
    let u := if Nat.blt pc 4600 then 0 else 1
    (List.range 16).any fun j => Nat.blt (gatePC u j) pc && Nat.ble pc (vecPC u j)
  else false

def keyTest (n : Nat) := (AluOp.setp .eq 32 false).apply [n,0]
def OpenGate (s : State) := (s.regs 3163).map keyTest = some 0

structure Guarded (s : State) : Prop where
  watch : Tensor.watch s.pc ≠ 0 → s.regs (Tensor.watch s.pc) = (s.regs 3163).map keyTest
  passed : insideGate s.pc → OpenGate s

def compareAt (k : Nat) : Flow.Line → Bool
  | (none,.alu (.setp .eq 32 false) d [.reg 3163,.imm 0]) => Nat.beq d k
  | _ => false

def control (pc : Nat) : Flow.Line → Bool
  | (some (k,true),.bra q) =>
    Nat.beq k (watch pc) && !Nat.beq k 0 && !Nat.beq q (pc+1)
  | _ => false

def guardedEdge (pc : Nat) (l : Flow.Line) (q : Nat) : Bool :=
  let d := watch q
  let keeps := !l.2.dsts.contains 3163
  (Nat.beq d 0 || (keeps &&
    (compareAt d l || (Nat.beq (watch pc) d && !l.2.dsts.contains d)))) &&
  (!insideGate q || (keeps &&
    (insideGate pc || (control pc l && Nat.beq q (pc+1)))))

noncomputable def guardedRow (pc : Nat) :=
  let l := lineAt pc
  (targets pc 5311 l.2).all (guardedEdge pc l) &&
  (!running pc || Nat.blt pc 4046 ||
    (!l.2.dsts.contains 3163 &&
      match l.2 with
      | .bra _ => control pc l
      | .tcLd .. => insideGate pc
      | _ => true))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 17000000 in
theorem guards_ok :
    (List.range 5309).all guardedRow = true := by decide +kernel

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.guards_ok

