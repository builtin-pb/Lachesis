import Kernels.FA4SplitContext.CorrQuiet
import Kernels.FA4SplitContext.SoftActive

/-! # What can precede the shared transpose
These action kinds all issue records. None writes a normal byte or
executes the 128-lane release at stage two of the named barrier. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile

def NoMarker {L} (x : Entry L) : Prop :=
  ∀ ⦃m r⦄, x.shape m r → ∀ l v, r.own[2]? ≠ some [.acc ⟨[l],
    .rmw (.strong (.relaxed,.release) .cta) (.bar (128,none) 0 128 1) none v⟩]

structure Passive {L} (x : Entry L) : Prop where
  free : StoreFree x
  active : x.Active
  other : NoMarker x

namespace Passive
variable {L : Type} {e : Env Reg L} {pc n v j a k : Nat} {x y z w : List L}

theorem load : Passive (read pc x v) :=
  ⟨.load,.load,by rintro _ _ ⟨_,rfl⟩ _ _; simp⟩

theorem twin : Passive (twins pc x y v j) :=
  ⟨.twin,.twin,by rintro _ _ ⟨_,_,rfl⟩ _ _; simp⟩

theorem quad : Passive (read4 pc x y z w v j a k) :=
  ⟨.quad,by rintro _ _ ⟨_,_,_,_,rfl⟩; simp,by rintro _ _ ⟨_,_,_,_,rfl⟩ _ _; simp⟩

theorem wait {odd} : Passive (observe pc x odd) :=
  ⟨.wait,.wait,by rintro _ _ ⟨_,_,rfl⟩ _ _; simp⟩

theorem arrive : Passive (release pc x n) :=
  ⟨.arrive,.arrive,by rintro _ _ ⟨_,rfl⟩ _ _; simp⟩

theorem endStep : Passive (L:=L) leave :=
  ⟨.endStep,.endStep,by rintro _ _ rfl _ _; simp⟩

theorem start : Passive (L:=L) Tile.start :=
  ⟨by rintro _ _ rfl _ _; simp,.start,by rintro _ _ rfl _ _; simp⟩

theorem fence {op} : Passive (L:=L) (fenceAt pc op) :=
  ⟨.fence,.fence,by rintro _ _ rfl _ _; simp⟩

theorem meeting {g} : Passive (exchange e pc g) := by
  refine ⟨.meeting,.meeting,?_⟩
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩|⟨rfl,_⟩⟩ _ _ <;>
    simp [StepOut.fail,syncEvs,meetEv]

theorem wg {l} : Passive (Tile.adjust e pc l) := by
  refine ⟨.wg,.adjust,?_⟩
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ _ _ <;>
    simp [StepOut.fail,syncEvs,meetEv]

theorem bar {id halt} (small : n ≠ 128) : Passive (Prepare.named e pc id n halt) := by
  refine ⟨.bar,.named,?_⟩
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ _ _ <;> cases halt <;>
    simp [StepOut.fail,syncEvs,barEvs,meetEv,small]

theorem barrier : Passive (Prepare.barrier e pc) := by
  refine ⟨?_,.barrier,?_⟩ <;>
    rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ _ _ <;>
    simp [StepOut.fail,syncEvs,barEvs,meetEv]

theorem tc {kind ops check} : Passive (tensor e pc a kind ops check) := by
  refine ⟨.tc,.tensor,?_⟩
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ _ _ <;> simp [syncEvs,meetEv]

theorem tcDone {store} : Passive (tensorWait e pc store) := by
  refine ⟨.tcDone,.tcWait,?_⟩
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ _ _ <;> simp [StepOut.fail,syncEvs,meetEv]

theorem scaled {vec} : Passive (rescaled e pc a x vec v) := by
  refine ⟨.scaled,?_,?_⟩ <;> rintro _ _ ⟨_,_,h⟩
  · exact tc.active h
  exact tc.other h

end Passive
end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Passive.scaled
