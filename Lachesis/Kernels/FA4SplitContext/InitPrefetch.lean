import Kernels.FA4SplitContext.InitStep

/-! # Prefetching the three parameter maps before the first election -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow Prepare

def baseRegs (c : FA4SplitContext.Call) (tid x w : Nat) : Regs :=
  (37,1024)::(43,w)::(39,tid)::loaded c tid x

variable {L : Type} {e : Env Reg L} {n m tid x : Nat} {c : FA4SplitContext.Call}
  {B : Nat → Nat → List L} {tail : List (Entry L)}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1700000 in
theorem prefetch_three (text : OfText e forward.line 5309 0) (area : SetupArea e B)
    (next : Walk e n 48 m (baseRegs c tid x 0) tail) :
    Walk e (n+17) 31 m (baseRegs c tid x 0) tail := by
  refine Go.alu (pc:=31) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=32) text rfl rfl rfl rfl ?_
  refine Go.alu (pc:=33) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=34) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=35) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=36) text rfl rfl rfl rfl rfl rfl ?_
  refine prefetch (pc:=37) (j:=0) text area (by decide) rfl rfl rfl ?_
  refine Go.alu (pc:=38) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=39) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=40) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=41) text rfl rfl rfl rfl rfl rfl ?_
  refine prefetch (pc:=42) (j:=1) text area (by decide) rfl rfl rfl ?_
  refine Go.alu (pc:=43) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=44) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=45) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=46) text rfl rfl rfl rfl rfl rfl ?_
  refine prefetch (pc:=47) (j:=2) text area (by decide) rfl rfl rfl ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

#print axioms prefetch_three
end Lachesis.FA4SplitContext.Tile
