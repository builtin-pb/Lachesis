import Kernels.FA4SplitContext.MatrixGates

/-! # Counting the meetings up to the first wait

Six stretches of the forward program read tensor cells. In a
rescale stretch each read has its matching store. The score reads
are followed by a barrier arrival. The output reads have independent
skip instructions, all testing the same register. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Prepare Combine.Control
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {pc : Nat}
  {ds : List Reg} {src : Src Reg} {op : Instr Reg}

open Corr.Fix (vecPC)

def ending (pc : Nat) :=
  if Nat.ble pc 2861 then 2861 else if Nat.ble pc 3198 then 3198 else
  if Nat.ble pc 3790 then 3790 else if Nat.ble pc 4022 then 4022 else
  if Nat.ble pc 4440 then 4440 else 5047

def rescales (base : Nat) : List Nat :=
  (List.range 8).flatMap fun j =>
    let last := base + 26*(j+1)
    [if Nat.beq j 0 then base else last-25,last]

def remaining (pc : Nat) :=
  let sites := match ending pc with
    | 2861 => [2407,2409,2648]
    | 3198 => [2967,2985,3017]
    | 3790 => rescales 3581
    | 4022 => rescales 3813
    | _ => (List.range 16).map (vecPC (if Nat.ble pc 4440 then 0 else 1))
  (sites.filter (Nat.ble pc)).length

def laneOp (pc : Nat) : Flow.Line → Bool
  | (none,.tcLd .s32x32b false _ _ 0 0) => true
  | (none,.tcSt .s32x32b false _ 0 0 _) => Nat.blt pc 4046
  | (none,.bar (.reg 1845) (.imm 64) .arrive) => Nat.beq pc 2648 || Nat.beq pc 3017
  | _ => false

def nextSite (pc : Nat) (l : Flow.Line) :=
  (!l.2.mask.isSome || laneOp pc l) &&
  (match l.2 with | .bra _ => Nat.ble 4046 pc | _ => true) &&
  running (pc+1) && Nat.beq (ending (pc+1)) (ending pc) &&
  Nat.beq (remaining pc) (remaining (pc+1) + if l.2.mask.isSome then 1 else 0)

noncomputable def row (pc : Nat) :=
  let l := lineAt pc
  !running pc ||
    if stop l then Nat.beq (ending pc) pc && Nat.beq (remaining pc) 0
    else nextSite pc l

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 65536 in
theorem counted : (List.range 5309).all row = true := by decide +kernel

theorem hot_bound (b : running pc) : pc < 5309 := by
  simp only [running,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at b
  omega

theorem moving (b : running pc) (ns : ¬stop (lineAt pc)) : nextSite pc (lineAt pc) := by
  have h := List.all_eq_true.mp counted pc (List.mem_range.mpr (hot_bound b))
  simpa only [row,b,Bool.not_true,Bool.false_or,if_neg ns] using h

def OnPath (s : State) : Prop :=
  running s.pc ∧ (4046 ≤ s.pc → OpenGate s)

theorem arrived (k : OnPath s) (last : stop (lineAt s.pc)) :
    remaining s.pc = 0 ∧ ending s.pc = s.pc := by
  have h := List.all_eq_true.mp counted s.pc (List.mem_range.mpr (hot_bound k.1))
  simp only [row,k.1,Bool.not_true,Bool.false_or,if_pos last,Bool.and_eq_true,Nat.beq_eq] at h
  exact h.symm

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.arrived

