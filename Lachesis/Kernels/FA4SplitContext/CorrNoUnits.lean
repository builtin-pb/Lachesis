import Kernels.FA4SplitContext.CorrStepDrop
import Kernels.FA4SplitContext.MapNoCopy

/-! # The portions of a correction lane that issue no units -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
open Tile.Loader (Quiet NoCopy)
open Dispatch (Location)

variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {B : Block c} {k : KLaunch} {e : Env Reg Location} {x y : List Location}
  {pc v w j u b z tid : Nat}

namespace Unissued

theorem named {n id halt} : NoCopy (Prepare.named e pc id n halt) := by
  rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ <;> rfl

theorem wait {store} : NoCopy (tensorWait e pc store) := by
  rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ <;> rfl

theorem pair : NoCopy (pairOut pc x y v w) := by
  rintro _ _ rfl; rfl

theorem scalar {allow} : NoCopy (Combine.store pc x allow) := by
  rintro _ _ ⟨_,_,rfl⟩; rfl

theorem quad {fs allow} : NoCopy (write4 pc fs allow) := by
  rintro _ _ ⟨_,_,rfl⟩; rfl

attribute [local simp] NoCopy.load NoCopy.twin NoCopy.quad NoCopy.wait NoCopy.arrive NoCopy.endStep
  NoCopy.fence NoCopy.meeting NoCopy.wg NoCopy.bar NoCopy.waitStart NoCopy.init
  Quiet.nil Quiet.cons Quiet.append named wait pair scalar quad

theorem setup (warp : t.2.2.val/128=2) : Quiet (startup c f t (t.2.2.val/32)) := by
  rw [startup,if_neg (by omega)]
  simp [firstSteps,Tile.arguments,broadcasts,joinInit]

theorem prelude : Quiet (lead c p t) := by
  simp only [lead,scan,loads,Tile.rounds,fetch,requestCount]
  split_ifs <;> simp

theorem idle (warp : t.2.2.val/128=2) : Quiet (standby c p f t) := by
  simp [standby,setup warp,prelude,closing]

theorem inputs : Quiet (cue c p t b) := by
  unfold cue choices Fix.prior
  split <;> simp [prelude,sizes,beginBars]

theorem finish {winner} : Quiet (handoff e (shared z) winner b) := by
  unfold handoff pickup closing
  split <;> simp

theorem logs {F} : Quiet (B.logs k tid z F) := by
  simp only [Block.logs,Block.putLog]
  split_ifs <;> simp

private theorem emit {Z} : Quiet (B.emit k tid u j Z) := by
  simp [Block.emit,Block.stripe]

private theorem later {Z} : Quiet (B.later k tid u j Z) := by
  unfold Block.later
  split
  · exact emit
  simp

theorem distribution {Z} : Quiet (B.distribution k z tid u Z) := by
  simp only [Block.distribution,Quiet.append,later,and_true]
  constructor
  · intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    exact .twin
  rw [Block.firstRow]
  split
  · simp [emit,Block.deferred,pickUp]
  simp

theorem preface {F} : Quiet (stats e z tid u F) := by simp [stats]

end Unissued
end Lachesis.FA4SplitContext.Corr.Fix
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Unissued.distribution
