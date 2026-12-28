import Kernels.FA4SplitContext.CorrIdle
import Kernels.FA4SplitContext.CorrRead4

/-! # A single release per correction warp, then the end message -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
variable {L : Type} {e : Env Reg L} {n m b : Nat}
  {B : Nat → Nat → List L} {winner : Fin 32}
  (text : OfText e forward.line 5309 0) (peers : e.peers full = 32)
  (box : Mail e B)

def pickup (e : Env Reg L) (B : Nat → Nat → List L) (b : Nat) :=
  observe 5299 (B 2368 8) false ::
    read4 5300 (B 2384 4) (B 2388 4) (B 2392 4) (B 2396 4) 0 0 b 0 ::
    release 5303 (B 2376 8) :: closing e

def dispatchRegs (b : Nat) : Regs := [(3151,1),(3152,0),(2983,b),(37,1024)]

include text peers box

set_option maxRecDepth 8192 in
private theorem pickup_walk (bound : b ≤ 4) :
    Walk e (n+12) 5297 m (dispatchRegs b) (pickup e B b) := by
  refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=3392) text rfl rfl rfl rfl rfl rfl ?_
  refine Tile.wait (v:=0) text rfl rfl rfl box.full rfl ?_
  refine get4 text rfl rfl rfl box.words (by decide) (by decide) (by omega) (by decide) ?_
  refine Go.alu (w:=0) text rfl rfl rfl rfl rfl
    (by rw [a_lts,ind_zero (by omega)]) ?_
  refine Go.alu (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine arrive text rfl rfl rfl box.empty rfl rfl (by decide) fun y => ?_
  refine Go.alu (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past text rfl rfl rfl rfl ?_
  exact finish text peers

def handoff (e : Env Reg L) (B : Nat → Nat → List L) (winner : Fin 32) (b : Nat) :=
  observe 5291 (B 264 8) true :: exchange e 5292 (fun _ => 0) ::
    ((if winner = e.lane then [release 5296 (B 256 8)] else []) ++ pickup e B b)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1100000 in
theorem handoff_walk (bound : b ≤ 4) (pick : e.elected full = some winner)
    (released : e.mbar (.sp .shared) 1288 = some (B 264 8))
    (filled : e.mbar (.sp .shared) 1280 = some (B 256 8)) :
    Walk e (n+19) 5290 m (dispatchRegs b) (handoff e B winner b) := by
  unfold handoff
  refine Go.alu (w:=1288) text rfl rfl rfl rfl rfl rfl ?_
  refine Tile.wait (v:=1) text rfl rfl rfl released rfl ?_
  refine elect text rfl rfl pick ?_
  refine Go.alu (w:=ind (winner ≠ e.lane)) text rfl rfl rfl rfl rfl ind_not ?_
  by_cases yes : winner = e.lane
  · rw [if_pos yes,List.singleton_append]
    refine Go.past text rfl rfl rfl (ind_zero (not_not.mpr yes)) ?_
    refine Go.alu (w:=1) text rfl rfl rfl rfl rfl rfl ?_
    refine arrive text rfl rfl rfl filled rfl rfl (by decide) fun v => ?_
    refine Go.sel ?_ (pickup_walk text peers box bound)
    repeat' first | exact True.intro | refine And.intro rfl ?_
  rw [if_neg yes,List.nil_append]
  refine Go.taken text rfl rfl rfl (ind_ne.mpr yes) ?_
  refine Go.sel ?_ (Go.mono (pickup_walk text peers box bound (n:=n)) (by omega))
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.handoff_walk
