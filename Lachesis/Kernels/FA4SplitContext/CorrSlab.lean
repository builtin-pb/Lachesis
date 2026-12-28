import Kernels.FA4SplitContext.CorrMultiply
import Kernels.FA4SplitContext.CorrTrim
import Kernels.FA4SplitContext.CorrTensorLane
import Kernels.FA4SplitContext.CorrTensorWait
import Kernels.FA4SplitContext.TileSync

/-! # One row's accumulator words, processed sixteen at a time
A rescale visits eight slices. The first also packs the factor, which
then survives through the remaining seven load-store pairs. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile

def addresses (tid u f : Nat) : Regs :=
  let r := 3216 + 402*u
  let col := 128+128*u
  [(r,tensorAddr tid col),(r-1,tensorAddr tid (col+16)),(r-2,tensorAddr tid (col+32)),
   (r-3,tensorAddr tid (col+48)),(r-4,tensorAddr tid (col+64)),(r-5,tensorAddr tid (col+80)),
   (r-6,tensorAddr tid (col+96)),(r-7,tensorAddr tid (col+112)),(r-13,f)]

def active (tid u f : Nat) (b : Regs) := addresses tid u f ++ b
def steady (tid u f : Nat) (b : Regs) := (3241+402*u,pair f f)::active tid u f b

def column (u j : Nat) := 128+128*u+16*j
def issuePC (u j : Nat) := 3581+232*u+26*j+(if j = 0 then 0 else 1)

def slab (e : Env Reg (Option Nat × Loc)) (x tid u j f : Nat) (v : Nat → Nat) :=
  let a := tensorAddr tid (column u j)
  let ls := rowCells x tid (column u j) 16
  [tcRead e (issuePC u j) a ls v,
   rescaled e (3581+232*u+26*(j+1)) a ls v f]

variable {S : Launches} {t : S.Thread} {b : Regs} {f u : Nat}

theorem Below.grow {i j : Nat} (low : Below i b) (le : i ≤ j) : Below j b :=
  fun d v h => (low d v h).trans_le le

theorem active_keeps (tid f : Nat) (stage : u = 0 ∨ u = 1) (low : Below 3203 b) :
    Below (3217+402*u) (active tid u f b) := by
  apply below (low.grow (by omega))
  rcases stage with rfl | rfl <;> rfl

theorem steady_keeps (tid f : Nat) (stage : u = 0 ∨ u = 1) (low : Below 3203 b) :
    Below (3266+402*u) (steady tid u f b) := by
  exact below (ks:=[(3241+402*u,pair f f)]) ((active_keeps tid f stage low).grow (by omega))
    (by rcases stage with rfl|rfl <;> rfl)

end Lachesis.FA4SplitContext.Corr.Fix
