import Kernels.FA4SplitContext.CorrFinal
import Kernels.FA4SplitContext.CorrStage

/-! # Shared statistic words kept until the log-sum stores -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile

def stats (e : Env Reg (Option Nat × Loc)) (x tid u : Nat) (F : Final) :=
  let B := Tile.shared x
  let w := 4044+609*u
  [release (4035+606*u) (B (if u=0 then 216 else 112) 8),
   Prepare.named e (4036+606*u) (slot tid u) 64 true,
   read (4037+609*u) (B (shift tid u) 4) F.total,
   read (4038+609*u) (B (shift tid u+1024) 4) F.ref,
   release (4039+609*u) (B (208+8*u) 8),
   observe w (B (160+8*u) 8) false,
   fenceAt (w+1) .tcAfter,fenceAt (w+2) (.proxy (.sp .shared))]

def raw0 (F : Final) (r : Regs) : Regs :=
  [(3185,F.nz),(3186,F.ref),(3187,F.total)] ++ r

def raw1 (F : Final) (r : Regs) : Regs :=
  [(3190,F.nz),(3189,F.ref),(3188,F.total)] ++ r

def nextHalf (F : Final) (r : Regs) (dst extent : Nat) : Regs :=
  [(4566,1),(4558,extent),(4556,dst)] ++ raw0 F r

end Lachesis.FA4SplitContext.Corr.Fix
