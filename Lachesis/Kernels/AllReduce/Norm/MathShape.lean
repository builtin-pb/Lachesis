import Kernels.AllReduce.Norm.EndGrid
import Kernels.AllReduce.Push.Turn
import Kernels.AllReduce.NormData
import Kernels.AllReduce.Shared

/-! # The two straight paths on either side of the warp reductions -/

namespace Lachesis.AllReduce.Norm
open Front Lachesis.Flow

def atRows (n x u a d s q z : ℕ) : Regs :=
  [(16,7168),(38,8*u),(41,1280+(14336+16*u)),(48,1280+(28672+16*u)),(59,1280+16*u)] ++
    atGrid n x u a d s q z

/-- The output uses the same eight widened numbers as the sum of squares. -/
def across (n x u a d s q z : ℕ) (P : ℕ → ℕ) : Regs :=
  [(16,7168),(38,8*u),(48,1280+(28672+16*u)),(140,P 140),(143,P 143),
   (146,P 146),(149,P 149),(152,P 152),(155,P 155),(158,P 158),(161,P 161)] ++
    atGrid n x u a d s q z

structure Rows (f g : VectorRead) (P : ℕ → ℕ) : Prop where
  size : P 16 = 7168
  sum : ∀ d < 4, P (96+d) = f.get d
  residual : ∀ d < 4, P (100+d) = g.get d
  pairs : ∀ d < 4, ResidualPair P d
  high : PackFour (P 120) (P 121) (P 126) (P 127) (P 135) (P 134) (P 136)
  low : PackFour (P 108) (P 109) (P 114) (P 115) (P 138) (P 137) (P 139)
  squares : ∀ d < 4, SquarePair P d (if d=0 then 0 else 139+6*d) (if d=3 then 95 else 145+6*d)

variable {S : Launches}

def rowActs (κ : Fin S.launches.length) (C : Calls) (j r x u i : ℕ) (f g : VectorRead)
    (P : ℕ → ℕ) : Actions :=
  [(i,readVec (sharedVec κ.val x rowName (16*u) 4 4) .weak f.told),
   (i+1,readVec (sharedVec κ.val x rowName (14336+16*u) 4 4) .weak g.told),
   (i+18,argumentRead (S:=S) κ 8 8 (.num (C.place (C.tensor j r .prenormed)))),
   (i+31,writeVec (heapVec κ.val 13 (14336*x+16*u) 8 2) .weak 8 [P 139,P 136])]

def outActs (κ : Fin S.launches.length) (C : Calls) (j r x u i : ℕ) (w : VectorRead)
    (R : ℕ → ℕ) : Actions :=
  [(i+4,argumentRead (S:=S) κ 592 4 (.num epsilon)),
   (i+7,readVec (sharedVec κ.val x rowName (28672+16*u) 4 4) .weak w.told),
   (i+8,argumentRead (S:=S) κ 596 4 (.num 0)),
   (i+53,argumentRead (S:=S) κ 0 8 (.num (C.place (C.tensor j r .output)))),
   (i+65,writeVec (heapVec κ.val 12 (14336*x+16*u) 8 2) .weak 8 [R 388,R 385])]

end Lachesis.AllReduce.Norm
