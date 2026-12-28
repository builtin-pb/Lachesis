import Kernels.FA4SplitContext.CorrInterval
import Kernels.FA4SplitContext.CorrBarrier
import Kernels.FA4SplitContext.CorrTrim
import Kernels.FA4SplitContext.TileWait

/-! # Initial two named barriers, separated by one signal to MMA -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile

variable {L : Type} {e : Env Reg L} {n m tid x b q h s : Nat} {tail : List (Entry L)}
  {B : Nat → Nat → List L} {c : FA4SplitContext.Call} (text : OfText e forward.line 5309 0)

def slot (tid u : Nat) : BarId := ⟨tid/32%4+(if u = 0 then 3 else 7),by split <;> omega⟩
def base (c : FA4SplitContext.Call) (tid x b q h s : Nat) : Regs :=
  [(3196,1232),(3195,1240),(3194,1024+4*(tid%128)),(3192,(AluOp.shl 32).apply [tid,2]),(3191,tid)] ++ interval c tid x b q h s

def beginBars (e : Env Reg L) (tid : Nat) (B : Nat → Nat → List L) :=
  [Prepare.named e 3554 (slot tid 0) 64 true, release 3557 (B 208 8), Prepare.named e 3558 (slot tid 1) 64 true]

set_option maxHeartbeats 600000 in
theorem laneMask {tid : Nat} (lt : tid < 512) :
    (AluOp.and 32).apply [(AluOp.shl 32).apply [tid,2],508] = 4*(tid%128) := by
  have eq : ∀ i : Fin 512,
      (AluOp.and 32).apply [(AluOp.shl 32).apply [i.val,2],508] = 4*(i.val%128) := by
    decide +kernel
  exact eq ⟨tid,lt⟩

theorem base_low : Below 3197 (base c tid x b q h s) :=
  below (ks:=base c tid x b q h s) (b:=[]) (by simp [Below]) rfl

include text in
set_option maxHeartbeats 850000 in
set_option maxRecDepth 16384 in
theorem ready (lt : tid < 512) (peers : e.peers full = 32)
    (mem : e.mbar (.sp .shared) 1232 = some (B 208 8))
    (next : Walk e n 3559 (m+2) (base c tid x b q h s) tail) :
    Walk e (n+10) 3549 m (interval c tid x b q h s) (beginBars e tid B ++ tail) := by
  refine Go.alu (w:=tid) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl (laneMask lt) ?_
  refine Go.alu (w:=1024+4*(tid%128)) text rfl rfl rfl rfl rfl (by rw [a_add]; omega) ?_
  refine Go.alu (w:=1240) text rfl rfl rfl rfl rfl rfl ?_
  refine syncNamed text peers (slot tid 0) 64 true rfl rfl rfl (by decide) ?_
  refine Go.alu (w:=1232) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine arrive text rfl rfl rfl mem rfl rfl (by decide) fun y => ?_
  refine syncNamed text peers (slot tid 1) 64 true rfl rfl rfl (by decide) ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.ready
