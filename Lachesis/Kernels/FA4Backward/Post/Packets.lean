import Kernels.FA4Backward.Post.Output

/-! # The fifteen ten-instruction output groups after the guarded reload

The branch on the column follows the address calculation except in
the first group. Its predicate is false in either position. -/

namespace Lachesis.Backward.Post
open Front Setup Script Lachesis.Flow

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def nextPC (x : Grad) (j : Nat) := outputReg x 440 396 + 10*j
def temp (x : Grad) (j : Nat) := outputReg x 572 530 + 7*j

structure AddressCode (x : Grad) (line : Nat → Flow.Line) (j pc d : Nat) : Prop where
  step : line pc = (none,.alu (.add 64) (d+3) [.reg (outputReg x 566 525),.imm (spacing x j)])
  mad : line (pc+1) = (none,.alu (.madLo 64) (d+4) [.reg (d+3),.reg 7,.reg (outputReg x 569 527)])
  shl : line (pc+2) = (none,.alu (.shl 64) (d+5) [.reg (d+4),.imm 1])
  addr : line (pc+3) = (none,.alu (.add 64) (d+6) [.reg 10,.reg (d+5)])

structure Packet (x : Grad) (line : Nat → Flow.Line) (j pc d : Nat) : Prop where
  row : line pc = (none,.alu (.or 32) d [.reg (outputReg x 426 387),.imm (8*j)])
  cmp : line (pc+1) = (none,.alu (.setp .ge 32 true) (d+1) [.reg d,.reg (outputReg x 565 524)])
  skip : line (pc+2) = (some (d+1,true),.bra (pc+10))
  col : line (pc+3) = (none,.alu (.setp .ge 32 true) (d+2) [.reg (outputReg x 437 396),.reg 9])
  whereGuard :
    (line (pc+4) = (some (d+2,true),.bra (pc+10)) ∧ AddressCode x line j (pc+5) d) ∨
    (AddressCode x line j (pc+4) d ∧ line (pc+8) = (some (d+2,true),.bra (pc+10)))
  store : line (pc+9) = (none,.st .weak (.sp .global) 4 (.disp (d+6) 64 0)
    (destinationSrc (channel x+8*(j-1))))

structure Packets (x : Grad) (line : Nat → Flow.Line) (N : Nat) : Prop where
  room : nextPC x 16 < N
  get : ∀ j, 0 < j → j < 16 → Packet x line j (nextPC x j) (temp x j)
  last : line (nextPC x 16) = (none,.exit)

theorem packetsQ : Packets .q finishQ.line 602 := by
  refine ⟨by decide,?_,rfl⟩
  intro j pos hi
  interval_cases j <;> refine ⟨rfl,rfl,rfl,rfl,?_,rfl⟩
  · exact .inl ⟨rfl,rfl,rfl,rfl,rfl⟩
  all_goals exact .inr ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩

theorem packetsKV {x : Grad} (hx : x ≠ .q) : Packets x finishKV.line 558 := by
  suffices key : Packets .k finishKV.line 558 by
    cases x with
    | q => contradiction
    | k => exact key
    | v =>
      obtain ⟨size,get,stop⟩ := key
      refine ⟨size,?_,stop⟩
      intro j pos hi
      obtain ⟨row,cmp,skip,col,guard,st⟩ := get j pos hi
      refine ⟨row,cmp,skip,col,?_,st⟩
      rcases guard with ⟨h,⟨a,b,c,d⟩⟩|⟨⟨a,b,c,d⟩,h⟩
      · exact .inl ⟨h,a,b,c,d⟩
      exact .inr ⟨⟨a,b,c,d⟩,h⟩
  refine ⟨by decide,?_,rfl⟩
  intro j pos hi
  interval_cases j <;> refine ⟨rfl,rfl,rfl,rfl,?_,rfl⟩
  · exact .inl ⟨rfl,rfl,rfl,rfl,rfl⟩
  all_goals exact .inr ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩

end Lachesis.Backward.Post
#print axioms Lachesis.Backward.Post.packetsQ
#print axioms Lachesis.Backward.Post.packetsKV
