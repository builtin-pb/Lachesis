import Kernels.FA4SplitContext.FBarClear
import Kernels.FA4SplitContext.CorrWarp
import Kernels.FA4SplitContext.CorrBarrier
import Kernels.FA4SplitContext.FBarRegs

/-! # Exactly two instructions use CTA barrier one
For computed barrier operands the live-register proof supplies the
actual ID. A different instruction cannot coincidentally use this ID. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Transpose
open Front Flow Prepare Tile
open Dispatch (Record Location)

def mark (e : Env Reg Location) (s : State) (u : Told) : Record :=
  ⟨syncEvs e s full 1 false u ++
    barEvs (e.bar 1) (128,none) 0 128 1 true (u.own 2) (u.own 3),[]⟩

def decline (e : Env Reg Location) (s : State) (u : Told) : Record :=
  ⟨[[meetEv e s full 1 u.ins],[.fail]],[]⟩

theorem stepMarker (e : Env Reg Location) (peers : e.peers full = 32)
    (s : State) (u : Told) (d : Pick) :
    (Instr.bar (.imm 1) (.imm 128) .sync).step e s u d = some
      (if MeetOk s u.ins && ArgOk 1 u.ins then
        (mark e s u, { s.adv with meets := s.meets + 1 })
       else (decline e s u,
          { s.past e (.bar (.imm 1) (.imm 128) .sync) d with meets := s.meets + 1 })) := by
  have id : s.barId e (.imm 1) = some 1 := rfl
  have imm (n : Nat) : s.val e (.imm n) = some n := rfl
  have wt : Lachesis.weight e = 1 := by unfold Lachesis.weight; rw [peers]; split <;> rfl
  have hc : e.barCount 128 true = some 128 := rfl
  simp only [Instr.step,id,imm,Option.bind_eq_bind,Option.bind_some,
    show (128 : Nat) % 2^32 = 128 from rfl,
    show ((BarForm.sync : BarForm Nat) != .arrive) = true from rfl,hc,wt,Option.pure_def]
  simp only [meetStep,Instr.mask,imm,Option.bind_eq_bind,Option.bind_some,
    show full % 2^32 = full from rfl,show full.testBit e.lane = true from allLanes _,guard,↓reduceIte,Option.pure_def]
  simp only [show (1 : BarId).val = 1 from rfl]
  split <;> rfl

def exceptOne (pc : Nat) (line : Guard Reg × Instr Reg) : Bool :=
  other line.2 || match line with
  | (none,.bar (.imm 1) (.imm 128) .sync) => Nat.beq pc 4443 || Nat.beq pc 5050
  | (_,.bar b _ form) =>
    (decide (form = .sync) || decide (form = .arrive)) &&
    (List.range 16).all (fun w => (opd 0 (Live.bank syncRegs pc w) b).any
      (fun x => !Nat.beq x 1 && Nat.blt x 16))
  | _ => false

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4500000 in
theorem slots :
    (List.range 5309).all (fun pc => exceptOne pc (lineAt pc)) = true := by decide +kernel

end Lachesis.FA4SplitContext.Corr.Fix.Transpose

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Transpose.slots
