import Kernels.FA4Backward.Main.LoadAddress
import Kernels.FA4Backward.Main.LoadBulk
import Kernels.FA4Backward.Main.Dispatch

/-! # Live registers of the load warp

At entry the K and V copies use the same column halves. The two
dimensions interchanged by transpose use the rank and the two
different row counters. Separate the invariant registers from the
six that advance on each back edge. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Script Lachesis.Flow

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {n m i k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}

def r335 (D : Setup S) (t : S.Thread) : Regs :=
  [(167, firstTile D t), (159, 256*pairX D t), (158,D.c.tiles), (157,0), (152,D.c.tiles),
   (147,pack D t/2), (146,batch D t), (145,pack D t), (143,ind (block t%2 ≠ 0))] ++ Init.ready D t

def r349 (D : Setup S) (t : S.Thread) : Regs :=
  [(181,1024+304), (180,1024+16), (179,32*firstTile D t), (178,1024),
   (177,origin D t .dot), (173,origin D t .log₂)] ++ r335 D t

def r357 (D : Setup S) (t : S.Thread) : Regs :=
  [(190,64*(block t%2)), (189,256*pairX D t + 128*(block t%2)), (187,block t%2)] ++ r349 D t

def qrow (t : S.Thread) (a : Nat) := 32*a + 16*(block t%2)

def r413 (D : Setup S) (t : S.Thread) : Regs :=
  (241,qrow t (firstTile D t)) :: r357 D t

def r468 (D : Setup S) (t : S.Thread) : Regs := (292,base t+214016) :: r413 D t

def r613 (D : Setup S) (t : S.Thread) : Regs := (425,base t+214528) :: r468 D t

def pointers (D : Setup S) (t : S.Thread) : Regs :=
  [(488,base t+214528), (487,base t+123904), (486,base t+115712), (485,base t+82944),
   (484,base t+214016), (482,base t+9216), (481,base t+1024), (480,base t+99328)] ++ r357 D t

/-- `i` counts completed iterations. Registers 466 and 468 test
the empty phases of the next query copy, 467 those of the
current transpose. The signed counter reaches -1 at the exit. -/
def frame (D : Setup S) (t : S.Thread) (i q phase : Nat) : Regs :=
  let a := firstTile D t + i
  [(492,128*a), (491,2^32+a-D.c.tiles), (489,32*(a+1)), (468,i%2), (467,phase%2),
   (466,i%2), (241,qrow t (firstTile D t + q))] ++ pointers D t

def r828 (D : Setup S) (t : S.Thread) (i : Nat) : Regs :=
  [(468,i%2), (467,(i+1)%2), (466,i%2)] ++ r357 D t

theorem rank_test (t : S.Thread) :
    AluOp.apply (.setp .ne 32 false) [block t%2,0] = ind (block t%2 ≠ 0) := by
  rw [a_ne,Nat.mod_eq_of_lt (by omega : block t%2 < 2^32)]
  rfl

theorem rank_zero (t : S.Thread) : ind (block t%2 ≠ 0) = 0 ↔ block t%2 = 0 := by
  simp [ind]

theorem localDisp (h : Active D t) {p : Nat} (hp : p < 231424) :
    some (ofInt 32 (((base t+p : Nat) : Int)+0)) = some (base t+p) :=
  congrArg some (ofInt_add (by omega) (h.shared_lt hp))

theorem tileDisp (h : Active D t) {p : Nat} (hp : p < 231424) :
    some (ofInt 32 (((base t : Nat) : Int)+(p : Int))) = some (base t+p) :=
  congrArg some (ofInt_add (by omega) (h.shared_lt hp))

end Lachesis.Backward.Main.Load
