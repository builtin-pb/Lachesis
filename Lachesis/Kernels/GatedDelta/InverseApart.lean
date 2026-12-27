import Kernels.GatedDelta.LayoutInverse

/-! # Two threads of warps 0 to 3 meet at a byte only across a barrier

Between two barriers of the block's 128 threads, all that is named in a
row and column is one warp's, and on one side of that warp's own barrier
it is one thread's. Both are functions of the byte, so one evaluation
over the threads and their lines decides it. -/

namespace Lachesis.GatedDelta
open Front Flow
namespace Inverse

/-- The barriers before a line. -/
def phase (pc : Nat) : Nat := ([1288,1414,1476,1518,1598,1611].filter fun b => Nat.blt b pc).length

/-- The row and the column of a pair of bytes. -/
def entry (x : Nat) : Nat × Nat := let a := 2*x; let b := a ^^^ ((a/8) &&& 112); (b/128, b%128/2)

/-- The warp that a pair of bytes of stage `s` belongs to at a line's phase. -/
def warpAt (s pc x : Nat) : Nat := let i := (entry x).1
  match phase pc with
  | 0 | 2 | 6 => i/16
  | 1 | 3 => 2*s + i/32
  | _ => 2*s + (i-32)/16

/-- The thread, and whether the line is one of those that have one. -/
def threadAt (s pc x : Nat) : Nat := let (i,j) := entry x
  match phase pc with
  | 0 | 6 => 32*(i/16) + 16*(j/16%2) + i%16
  | 1 => 64*s + i
  | _ => 32*warpAt s pc x + 4*(i%8) + j%8/2
def single (pc : Nat) : Bool := phase pc == 0 || phase pc == 1 || phase pc == 6 || pc ∈ [1446,1475,1517,1604,1610]

def within (L : Layout) (p pc : Nat) : Bool := (L.spans p pc).all fun s => Nat.beq (s.1%2) 0 && Nat.beq (s.2%2) 0 && Nat.ble (s.1+s.2) 8192
def warpOk (p pc s : Nat) : Bool := phase pc == 4 || (layout.spans p pc).all fun r => (List.range (r.2/2)).all fun b => Nat.beq (warpAt s pc (r.1/2+b)) (p/32)
def threadOk (p pc s : Nat) : Bool := !single pc || (layout.spans p pc).all fun r => (List.range (r.2/2)).all fun b => Nat.beq (threadAt s pc (r.1/2+b)) p

/-- The own lines of the inverses in a block, with their stages. -/
def lines (h : Nat) : List (Nat × Nat) := (block h).flatMap fun c => (c.uses.filter fun u => u.part == .own c.pos && u.zone == .inverse).map fun u => (c.pos,u.j)

def fitOk (p pc : Nat) : Bool := Nat.beq (off p pc % 16) 0 && Nat.ble (off p pc + 16) 8192
def clearOk (p pc : Nat) : Bool := (layout.spans p pc).tails.all fun
  | [] => true
  | a :: l => l.all fun b => Nat.ble (a.1+a.2) b.1 || Nat.ble (b.1+b.2) a.1

def checks (p : Nat) : Bool := (lines (p/64)).all (fun x => within layout p x.1 && warpOk p x.1 x.2 && threadOk p x.1 x.2) &&
  (rowed ++ rowed').all (fitOk p) && rowed'.all (clearOk p)

end Inverse


end Lachesis.GatedDelta
