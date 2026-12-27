import Kernels.AllReduce.Poll.Spin
import Kernels.AllReduce.Code

/-!
# One description of the polling code in both texts

Each group checks all four words together and then, if needed, separately.
Except in the last two groups of the push, the first comparison is repeated
after the branch. At the end of a slow path the push also reloads the
untested slots. A fast path jumps directly to the next group.
-/

namespace Lachesis.AllReduce.Poll
open Front Flow

structure Layout where
  start : Nat
  count : Nat
  data : Nat
  top : Nat
  ptr : Nat → Nat
  pc : Nat → Nat
  pred : Nat → Nat
  extra : Nat → Nat

def Layout.tmp (g : Layout) := g.data + 4*g.count

def check (p x : Nat) : Flow.Line :=
  (none, .alu (.setp .ne 32 false) p [.reg x,.imm (2^31)])

def both (p x y : Nat) : Flow.Line := (none,.alu (.and 1) p [.reg x,.reg y])

def jump (p pc : Nat) : Flow.Line := (some (p,true),.bra pc)

structure AllFour (f : Nat → Flow.Line) (pc d p target : Nat) : Prop where
  a : f pc = check p d
  b : f (pc+1) = check (p+1) (d+1)
  ab : f (pc+2) = both (p+2) p (p+1)
  c : f (pc+3) = check (p+3) (d+2)
  abc : f (pc+4) = both (p+4) (p+2) (p+3)
  d' : f (pc+5) = check (p+5) (d+3)
  abcd : f (pc+6) = both (p+6) (p+4) (p+5)
  skip : f (pc+7) = jump (p+6) target

structure First (f : Nat → Flow.Line) (pc d a p extra : Nat) : Prop where
  test : (extra = 0 ∧ f pc = jump p (pc+3)) ∨
    extra = 1 ∧ f pc = check (p+7) d ∧ f (pc+1) = jump (p+7) (pc+4)
  wait : f (pc+extra+1) = (none, spin (p+7+extra) a)
  reload : f (pc+extra+2) = (none,load d a)

structure Later (f : Nat → Flow.Line) (pc d a p w : Nat) : Prop where
  test : f pc = check p (d+w)
  skip : f (pc+1) = jump p (pc+5)
  addr : f (pc+2) = (none,.alu (.add 64) (p+1) [.reg a,.imm (4*w)])
  wait : f (pc+3) = (none,spin (p+2) (p+1))
  reload : f (pc+4) = (none,load d a)

structure Group (f : Nat → Flow.Line) (N : Nat) (g : Layout) (q : Nat) : Prop where
  tmp : g.tmp ≤ g.pred q
  high : g.pred q + 21 + g.extra q ≤ g.top
  next : g.pc (q+1) = g.pc q + 26 + g.extra q + (g.count-(q+1))
  limit : g.pc (q+1) ≤ N
  all : AllFour f (g.pc q) (g.data+4*q) (g.pred q) (g.pc (q+1))
  first : First f (g.pc q+8) (g.data+4*q) (g.ptr q) (g.pred q) (g.extra q)
  later : ∀ i < 3, Later f (g.pc q+8+g.extra q+3+5*i) (g.data+4*q) (g.ptr q)
    (g.pred q+9+g.extra q+4*i) (i+1)
  refresh : ∀ i < g.count-(q+1), f (g.pc q+26+g.extra q+i) =
    (none,load (g.data+4*(q+1+i)) (g.ptr (q+1+i)))

structure Code (f : Nat → Flow.Line) (N : Nat) (g : Layout) : Prop where
  start : g.pc 0 = g.start+g.count
  bound : g.pc 0 ≤ N
  ptr : ∀ q < g.count, g.ptr q < g.data
  loads : ∀ q < g.count, f (g.start+q) = (none,load (g.data+4*q) (g.ptr q))
  group : ∀ q < g.count, Group f N g q

def pushLayout : Layout where
  start := 148
  count := 8
  data := 136
  top := 342
  ptr q := if q = 0 then 127 else 128+q
  pc q := [156,190,223,255,286,316,345,372,398].getD q 0
  pred q := if q = 7 then 321 else 168+22*q
  extra q := if q < 6 then 1 else 0

def normLayout : Layout where
  start := 67
  count := 1
  data := 68
  top := 94
  ptr _ := 67
  pc q := 68+27*q
  pred _ := 72
  extra _ := 1

end Lachesis.AllReduce.Poll
