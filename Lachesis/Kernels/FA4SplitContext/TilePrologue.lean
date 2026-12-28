import Kernels.FA4SplitContext.TileBank
import Kernels.FA4SplitContext.TileInitial
import Kernels.FA4SplitContext.TileSetup

/-! # The dispatcher path in the last two warps

Each of W14 and W15 skips W0's initializations and reaches the same two
barriers. The first shuffle broadcasts the base, the next two the warp
number. The special registers remain in scope at the role split. -/

namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow Prepare

def prologue (e : Env Reg L) (w : L) (r : Nat) :=
  [exchange e 26 (fun _ => 1024),exchange e 29 (fun _ => r),exchange e 30 (fun _ => r),
    initFence 160,barrier e 161,initFence 176,barrier e 177,adjust e 180 w]

variable {L : Type} {e : Env Reg L} {n m x tid r : Nat} {tail : List (Entry L)}
  {c : FA4SplitContext.Call} {w : L}
  (text : OfText e forward.line 5309 0)
  (word : e.wg = some w) (peers : e.peers full = 32)

include text word peers in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
private theorem dispatch (hr : r = 14 ∨ r = 15)
    (next : Walk e n 366 (m+3) ((64,1040)::dispatched c tid x r) tail) :
    Walk e (n+15) 158 m ((64,1040)::(37,1024)::(43,r)::loaded c tid x)
      (initFence 160 :: barrier e 161 :: initFence 176 :: barrier e 177 :: adjust e 180 w :: tail) := by
  refine Go.alu (pc:=158) (w:=3392) text rfl rfl rfl rfl rfl (by rcases hr with rfl|rfl <;> rfl) ?_
  refine Go.alu (pc:=159) (w:=1) text rfl rfl rfl rfl rfl (by rcases hr with rfl|rfl <;> rfl) ?_
  refine fence (pc:=160) text rfl rfl ?_
  refine sync (pc:=161) text peers rfl rfl ?_
  refine Go.taken (pc:=162) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=168) (w:=1) text rfl rfl rfl rfl rfl (by rcases hr with rfl|rfl <;> rfl) ?_
  refine Go.alu (pc:=169) (w:=3400) text rfl rfl rfl rfl rfl (by rcases hr with rfl|rfl <;> rfl) ?_
  refine Go.taken (pc:=170) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine fence (pc:=176) text rfl rfl ?_
  refine sync (pc:=177) text peers rfl rfl ?_
  refine Go.alu (pc:=178) (w:=0) text rfl rfl rfl rfl rfl (by rcases hr with rfl|rfl <;> rfl) ?_
  refine Go.past (pc:=179) text rfl rfl rfl rfl ?_
  refine setmax (pc:=180) text rfl rfl word ?_
  refine Go.alu (pc:=181) (w:=1) text rfl rfl rfl rfl rfl (by rcases hr with rfl|rfl <;> rfl) ?_
  refine Go.taken (pc:=182) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

include text in
set_option maxHeartbeats 1900000 in
set_option maxRecDepth 16384 in
private theorem skipInitialization (hr : r = 14 ∨ r = 15)
    (next : Walk e n 158 m ((64,1040)::(37,1024)::(43,r)::loaded c tid x) tail) :
    Walk e (n+24) 48 m ((37,1024)::(43,r)::loaded c tid x) tail := by
  refine Go.alu (pc:=48) (w:=1) text rfl rfl rfl rfl rfl (by rcases hr with rfl|rfl <;> rfl) ?_
  refine Go.taken (pc:=49) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=56) (w:=1) text rfl rfl rfl rfl rfl (by rcases hr with rfl|rfl <;> rfl) ?_
  refine Go.alu (pc:=57) (w:=1040) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=58) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=73) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=74) (w:=1) text rfl rfl rfl rfl rfl (by rcases hr with rfl|rfl <;> rfl) ?_
  refine Go.taken (pc:=75) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=90) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=91) (w:=1) text rfl rfl rfl rfl rfl (by rcases hr with rfl|rfl <;> rfl) ?_
  refine Go.alu (pc:=92) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=93) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=106) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=107) (w:=1) text rfl rfl rfl rfl rfl (by rcases hr with rfl|rfl <;> rfl) ?_
  refine Go.taken (pc:=108) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=121) (w:=1) text rfl rfl rfl rfl rfl (by rcases hr with rfl|rfl <;> rfl) ?_
  refine Go.taken (pc:=122) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=135) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=136) (w:=1) text rfl rfl rfl rfl rfl (by rcases hr with rfl|rfl <;> rfl) ?_
  refine Go.alu (pc:=137) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=138) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=150) (w:=1) text rfl rfl rfl rfl rfl (by rcases hr with rfl|rfl <;> rfl) ?_
  refine Go.alu (pc:=151) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=152) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

include text word peers in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
theorem lastWarps (hr : r = 14 ∨ r = 15) (hw : tid/32 = r)
    (next : Walk e n 366 (m+6) ((64,1040)::dispatched c tid x r) tail) :
    Walk e (n+47) 25 m (loaded c tid x) (prologue e w r ++ tail) := by
  refine Go.alu (pc:=25) (w:=1024) text rfl rfl rfl rfl rfl (by rcases hr with rfl|rfl <;> rfl) ?_
  refine gather (pc:=26) (j:=0) text (fun _ => 1024) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.alu (pc:=27) (w:=tid) text rfl rfl rfl rfl rfl (by rcases hr with rfl|rfl <;> rfl) ?_
  refine Go.alu (pc:=28) (w:=r) text rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_shr,Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]
    exact hw
  refine gather (pc:=29) (j:=0) text (fun _ => r) rfl rfl rfl rfl (by omega) (by decide) ?_
  refine gather (pc:=30) (j:=0) text (fun _ => r) rfl rfl rfl rfl (by omega) (by decide) ?_
  refine Go.alu (pc:=31) (w:=1) text rfl rfl rfl rfl rfl (by rcases hr with rfl|rfl <;> rfl) ?_
  refine Go.taken (pc:=32) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.sel ?_ (skipInitialization text hr (dispatch text word peers hr next))
  repeat' first | exact True.intro | refine And.intro rfl ?_

include text word peers in
set_option maxRecDepth 16384 in
theorem schedulerWarp (hl : e.lane.val = tid%32) (hw : tid/32 = 15)
    (next : Walk e n 370 (m+6) (first c e.lane x) tail) :
    Walk e (n+51) 25 m (loaded c tid x) (prologue e w 15 ++ tail) := by
  refine lastWarps text word peers (Or.inr rfl) hw ?_
  refine Go.alu (pc:=366) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=367) text rfl rfl rfl rfl ?_
  refine Go.alu (pc:=368) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=369) text rfl rfl rfl rfl ?_
  refine Go.sel ?_ next
  rw [hl]
  repeat' first | exact True.intro | refine And.intro rfl ?_

include text word peers in
theorem loaderWarp (hw : tid/32 = 14)
    (next : Walk e n 744 (m+6) ((64,1040)::dispatched c tid x 14) tail) :
    Walk e (n+49) 25 m (loaded c tid x) (prologue e w 14 ++ tail) := by
  refine lastWarps text word peers (Or.inl rfl) hw ?_
  refine Go.alu (pc:=366) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=367) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.schedulerWarp
