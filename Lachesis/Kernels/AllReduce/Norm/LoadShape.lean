import Kernels.AllReduce.Norm.MathShape

/-! # Initial copies and the receipt of a sum in the norm -/

namespace Lachesis.AllReduce.Norm
open Front Lachesis.Flow

variable {S : Launches}

/-- All rows have the same length, hence the same offset for this thread. -/
def atLoad (C : Calls) (r n x u : ℕ) (v : VectorRead) : Regs :=
  [(16,7168),(30,C.place (8+r)+32),(33,v.get 2),(37,C.buffer r r),(38,8*u),
    (41,1280+(14336+16*u)),(47,16*u),(48,1280+(28672+16*u)),(53,896)] ++
    atGrid n x u (C.place (8+r)) (v.get 0) (v.get 1) (v.get 2) (v.get 3)

def copied (src dst : List Location) (v : Val) : Record :=
  ⟨[[.issue .cpAsync]],[[⟨src,.read .weak (.feed .src) v⟩,⟨dst,.copy 0⟩]]⟩

def loadActs (κ : Fin S.launches.length) (C : Calls) (j r x u i : ℕ)
    (v : VectorRead) (first : Bool) (a b : Val) : Actions :=
  [(i+4,argumentRead (S:=S) κ 588 4 (.num 7168)),
   (i+16,⟨[[.launchDependents first]],[]⟩),
   (i+17,argumentRead (S:=S) κ 640 8 (.num (C.place (8+r)))),
   (i+20,readVec (heapVec κ.val 8 0 4 4) .weak v.told),
   (i+23,argumentRead (S:=S) κ 560 8 (.num (C.buffer r r))),
   (i+29,argumentRead (S:=S) κ 24 8 (.num (C.place (C.tensor j r .residual)))),
   (i+33,copied (heapBytes κ.val 10 (14336*x+16*u) 16)
     (sharedBytes κ.val x rowName (14336+16*u) 16) a),
   (i+35,⟨[[.commitGroup false]],[]⟩),
   (i+39,argumentRead (S:=S) κ 32 8 (.num (C.place (C.tensor j r .gamma)))),
   (i+42,copied (heapBytes κ.val 11 (16*u) 16)
     (sharedBytes κ.val x rowName (28672+16*u) 16) b),
   (i+43,⟨[[.commitGroup false]],[]⟩)]

/-- The pointer computed even for arbitrary replies to the word load. -/
def ptr (C : Calls) (r x u : ℕ) (v : VectorRead) : ℕ :=
  let twice := v.get 0 * 2 % 2^32
  let half := v.get 2 % 2^32 / 2
  ((C.buffer r r + ((twice ||| 1) % 2^32)*half)%2^64 + (14336*x+16*u))%2^64

def save (κ x u k : ℕ) (V : ℕ → ℕ) : Actions :=
  [(k,writeVec (sharedVec κ x rowName (16*u) 4 4) .weak 4 [V 0,V 1,V 2,V 3]),
   (k+2,⟨[[.asyncWait (.group false 1)]],[]⟩)]

end Lachesis.AllReduce.Norm
