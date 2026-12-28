import Kernels.FA4SplitContext.FBarId
import Kernels.FA4SplitContext.TileSetup
import Kernels.FA4SplitContext.MatrixRegions

/-! # Decoded accesses to the tensor allocation barrier -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Gate
open Front Flow
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {i j k n x m : Nat}
  {y : Ev Location}

open Prepare

def mark (e : Env Reg Location) (s : State) (u : Told) (wait : Bool) : Record :=
  ⟨syncEvs e s full 2 false u ++
    barEvs (e.bar 2) (416,none) 0 416 1 wait (u.own 2) (u.own 3),[]⟩

def decline (e : Env Reg Location) (s : State) (u : Told) : Record :=
  ⟨[[meetEv e s full 2 u.ins],[.fail]],[]⟩

def op (wait : Bool) : Instr Reg :=
  .bar (.imm 2) (.imm 416) (if wait then .sync else .arrive)

theorem perform (e : Env Reg Location) (peers : e.peers full = 32)
    (s : State) (u : Told) (d : Pick) (wait : Bool) :
    (op wait).step e s u d = some
      (if MeetOk s u.ins && ArgOk 2 u.ins then
        (mark e s u wait, { s.adv with meets := s.meets + 1 })
       else (decline e s u,
          { s.past e (op wait) d with meets := s.meets + 1 })) := by
  have id : s.barId e (.imm 2) = some 2 := rfl
  have imm (n : Nat) : s.val e (.imm n) = some n := rfl
  have wt : Lachesis.weight e = 1 := by unfold Lachesis.weight; rw [peers]; split <;> rfl
  have hc (w : Bool) : e.barCount 416 w = some 416 := by cases w <;> rfl
  cases wait <;>
    simp only [op,Bool.false_eq_true,Instr.step,id,imm,Option.bind_eq_bind,Option.bind_some,↓reduceIte,
      show (416 : Nat) % 2^32 = 416 from rfl,
      show ((BarForm.sync : BarForm Nat) != .arrive) = true from rfl,
      show ((BarForm.arrive : BarForm Nat) != .arrive) = false from rfl,hc,wt,Option.pure_def]
  all_goals
    simp only [meetStep,Instr.mask,imm,Option.bind_eq_bind,Option.bind_some,
      show full % 2^32 = full from rfl,show full.testBit e.lane = true from allLanes _,
      guard,↓reduceIte,Option.pure_def]
    simp only [show (2 : BarId).val = 2 from rfl]
    split <;> rfl


def ids (pc : Nat) (line : Guard Reg × Instr Reg) : Bool :=
  other line.2 || match line with
  | (none,.bar (.imm 2) (.imm 416) .sync) => syncPC pc
  | (none,.bar (.imm 2) (.imm 416) .arrive) => retired pc
  | (_,.bar b _ form) =>
    (decide (form = .sync) || decide (form = .arrive)) &&
    (List.range 16).all (fun w => (opd 0 (Live.bank syncRegs pc w) b).any
      (fun x => !Nat.beq x 2 && Nat.blt x 16))
  | _ => false

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4500000 in
theorem slots :
    (List.range 5309).all (fun pc => ids pc (lineAt pc)) = true := by decide +kernel

end Lachesis.FA4SplitContext.Tile.Matrix.Gate
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Gate.slots
