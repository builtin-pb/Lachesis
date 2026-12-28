import Kernels.FA4SplitContext.InitInputs
import Kernels.FA4SplitContext.InitOutputs
import Kernels.FA4SplitContext.InitCorrections
import Kernels.FA4SplitContext.InitMail

/-! # Common warp setup through the second CTA barrier -/

namespace Lachesis.FA4SplitContext.Tile
open Front Flow Prepare

variable {L : Type} {e : Env Reg L} {n m tid x r : Nat} {c : FA4SplitContext.Call}
  {B : Nat → Nat → List L} {winner : Fin 32} {tail : List (Entry L)}
  (text : OfText e forward.line 5309 0) (area : SetupArea e B)
  (pick : e.elected full = some winner) (peers : e.peers full = 32)

def broadcasts (e : Env Reg L) (w : Nat) :=
  [exchange e 26 (fun _ => 1024),exchange e 29 (fun _ => w),exchange e 30 (fun _ => w)]

def initWork (e : Env Reg L) (B : Nat → Nat → List L) (winner : Fin 32) :=
  stageInputs e B (winner = e.lane) ++ stageOutputs e B (winner = e.lane) ++
    stageCorrections e B (winner = e.lane) ++ stageMail e B (winner = e.lane)

def initialized (c : FA4SplitContext.Call) (tid x w : Nat) : Regs :=
  (137,3400)::(130,3392)::baseRegs c tid x w

include text in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
theorem identify (hw : tid/32 = r) (limit : r < 16)
    (next : Walk e n 31 (m+3) (baseRegs c tid x r) tail) :
    Walk e (n+6) 25 m (loaded c tid x) (broadcasts e r ++ tail) := by
  refine Go.alu (pc:=25) (w:=1024) text rfl rfl rfl rfl rfl rfl ?_
  refine gather (pc:=26) (j:=0) text (fun _ => 1024) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.alu (pc:=27) (w:=tid) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=28) (w:=r) text rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_shr,Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]
    exact hw
  refine gather (pc:=29) (j:=0) text (fun _ => r) rfl rfl rfl rfl (by omega) (by decide) ?_
  refine gather (pc:=30) (j:=0) text (fun _ => r) rfl rfl rfl rfl (by omega) (by decide) ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

include text area pick peers in
theorem zero_init
    (next : Walk e n 178 (m+18) (initialized c tid x 0) tail) :
    Walk e (n+147) 31 m (baseRegs c tid x 0) (initWork e B winner ++ tail) := by
  simp only [initWork,List.append_assoc]
  refine prefetch_three text area ?_
  refine stageInputs_path text area pick ?_
  refine stageOutputs_path text area pick ?_
  refine stageCorrections_path text area pick ?_
  exact stageMail_path text area pick peers next

def joinInit (e : Env Reg L) :=
  [initFence 160,barrier e 161,initFence 176,barrier e 177]

include text peers in
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 16384 in
theorem other_init (nz : 0 < r) (lim : r < 16)
    (next : Walk e n 178 (m+2) (initialized c tid x r) tail) :
    Walk e (n+36) 31 m (baseRegs c tid x r) (joinInit e ++ tail) := by
  have diff : AluOp.apply (.setp .ne 32 false) [r,0] = 1 := by
    rw [a_ne,Nat.mod_eq_of_lt (by omega),ind_one (by omega)]
  refine Go.alu (pc:=31) (w:=1) text rfl rfl rfl rfl rfl diff ?_
  refine Go.taken (pc:=32) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=48) (w:=1) text rfl rfl rfl rfl rfl diff ?_
  refine Go.taken (pc:=49) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=56) (w:=1) text rfl rfl rfl rfl rfl diff ?_
  refine Go.alu (pc:=57) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=58) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=73) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=74) (w:=1) text rfl rfl rfl rfl rfl diff ?_
  refine Go.taken (pc:=75) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=90) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=91) (w:=1) text rfl rfl rfl rfl rfl diff ?_
  refine Go.alu (pc:=92) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=93) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=106) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=107) (w:=1) text rfl rfl rfl rfl rfl diff ?_
  refine Go.taken (pc:=108) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=121) (w:=1) text rfl rfl rfl rfl rfl diff ?_
  refine Go.taken (pc:=122) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=135) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=136) (w:=1) text rfl rfl rfl rfl rfl diff ?_
  refine Go.alu (pc:=137) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=138) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=150) (w:=1) text rfl rfl rfl rfl rfl diff ?_
  refine Go.alu (pc:=151) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=152) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=158) (w:=3392) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=159) (w:=1) text rfl rfl rfl rfl rfl diff ?_
  refine fence (pc:=160) text rfl rfl ?_
  refine sync (pc:=161) text peers rfl rfl ?_
  refine Go.taken (pc:=162) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=168) (w:=1) text rfl rfl rfl rfl rfl diff ?_
  refine Go.alu (pc:=169) (w:=3400) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=170) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine fence (pc:=176) text rfl rfl ?_
  refine sync (pc:=177) text peers rfl rfl ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

#print axioms zero_init
#print axioms other_init
end Lachesis.FA4SplitContext.Tile
