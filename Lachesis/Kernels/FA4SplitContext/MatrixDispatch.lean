import Kernels.FA4SplitContext.MatrixInputs
import Kernels.FA4SplitContext.TilePrologue

/-! # W12 skips initialization and retains Q,K,V barrier bases -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare

variable {L : Type} {e : Env Reg L} {n m x tid : Nat} {tail : List (Entry L)}
  {c : FA4SplitContext.Call} {w : L}
  (text : OfText e forward.line 5309 0)
  (word : e.wg = some w) (peers : e.peers full = 32)

include text word peers in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
private theorem dispatch (hl : e.lane.val = tid%32)
    (next : Walk e n 1360 (m+3) (entry c e.lane x) tail) :
    Walk e (n+17) 158 m ((64,1040)::(73,1120)::(83,1152)::(85,1136)::(94,1184)::(37,1024)::(43,12)::loaded c tid x)
      (initFence 160 :: barrier e 161 :: initFence 176 :: barrier e 177 :: adjust e 180 w :: tail) := by
  refine Go.alu (pc:=158) (w:=3392) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=159) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine fence (pc:=160) text rfl rfl ?_
  refine sync (pc:=161) text peers rfl rfl ?_
  refine Go.taken (pc:=162) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=168) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=169) (w:=3400) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=170) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine fence (pc:=176) text rfl rfl ?_
  refine sync (pc:=177) text peers rfl rfl ?_
  refine Go.alu (pc:=178) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=179) text rfl rfl rfl rfl ?_
  refine setmax (pc:=180) text rfl rfl word ?_
  refine Go.alu (pc:=181) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=182) text rfl rfl rfl rfl ?_
  refine Go.alu (pc:=183) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=184) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.sel ?_ next
  rw [hl]
  repeat' first | exact True.intro | refine And.intro rfl ?_

include text in
set_option maxHeartbeats 1900000 in
set_option maxRecDepth 16384 in
private theorem skipInitialization
    (next : Walk e n 158 m ((64,1040)::(73,1120)::(83,1152)::(85,1136)::(94,1184)::(37,1024)::(43,12)::loaded c tid x) tail) :
    Walk e (n+24) 48 m ((37,1024)::(43,12)::loaded c tid x) tail := by
  refine Go.alu (pc:=48) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=49) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=56) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=57) (w:=1040) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=58) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=73) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=74) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=75) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=90) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=91) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=92) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=93) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=106) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=107) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=108) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=121) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=122) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=135) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=136) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=137) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=138) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=150) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=151) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=152) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

include text word peers in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
theorem matrixWarp (hl : e.lane.val = tid%32) (hw : tid/32 = 12)
    (next : Walk e n 1360 (m+6) (entry c e.lane x) tail) :
    Walk e (n+49) 25 m (loaded c tid x) (prologue e w 12 ++ tail) := by
  refine Go.alu (pc:=25) (w:=1024) text rfl rfl rfl rfl rfl rfl ?_
  refine gather (pc:=26) (j:=0) text (fun _ => 1024) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.alu (pc:=27) (w:=tid) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=28) (w:=12) text rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_shr,Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]
    exact hw
  refine gather (pc:=29) (j:=0) text (fun _ => 12) rfl rfl rfl rfl (by omega) (by decide) ?_
  refine gather (pc:=30) (j:=0) text (fun _ => 12) rfl rfl rfl rfl (by omega) (by decide) ?_
  refine Go.alu (pc:=31) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=32) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.sel ?_ (skipInitialization text (dispatch text word peers hl next))
  repeat' first | exact True.intro | refine And.intro rfl ?_


end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.matrixWarp
