import Kernels.MegaMoeEightGpus.PubT

/-! # Tasks, as the parts of the proof speak of them -/

namespace Lachesis.MegaMoeEightGpus.World
open Front Flow Warp Exec

variable {k : Job} {C : Calls}

/-- The scheduler tells block `c`, in turn `n`, that word `x` of the task is `y`. The words: 0 the kind, 1 or 2 for a first or second product of an expert, 3 or 4 of the shared one, and 0 for the end; 1 the expert; 2 the block of rows, counted from the expert's first; 3 the slice of the matrix, of 16; 4 the block of rows, counted from the first expert's (of the shared one's own, for kinds 3 and 4); 5 its rows; 6 and 7 the numbers of a row. -/
def Posted (W : World k C) (c n x y : Nat) : Prop := ∃ (u : Thread k) (iu : Nat), W.Told8 c n x y u iu
/-- A task of kind `kd` for slice `s` of block `b` is turn `n` of block `c`'s pair. -/
def Tasked (W : World k C) (c n kd b s : Nat) : Prop := W.Posted c n 0 kd ∧ W.Posted c n 4 b ∧ W.Posted c n 3 s

end Lachesis.MegaMoeEightGpus.World
