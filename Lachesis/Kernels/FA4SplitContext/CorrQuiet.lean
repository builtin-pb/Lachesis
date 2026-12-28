import Kernels.FA4SplitContext.CorrCue
import Kernels.FA4SplitContext.CorrGather
import Kernels.FA4SplitContext.CorrInfo

/-! # Entries that issue no ordinary store in the thread
Tensor issues have their own unit. The action prior to such a unit is
an issue and a meeting, even when the meeting has no matching reply. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile

def StoreFree {L} (x : Entry L) : Prop :=
  ∀ ⦃m r⦄, x.shape m r → ∀ fp v, Ev.acc ⟨fp,.write .weak v⟩ ∉ r.own.flatten

namespace StoreFree
variable {L : Type} {e : Env Reg L} {pc n v j a k : Nat} {x y z w : List L}

theorem load : StoreFree (read pc x v) := by
  rintro _ _ ⟨_,rfl⟩ _ _
  simp

theorem twin : StoreFree (twins pc x y v j) := by
  rintro _ _ ⟨_,_,rfl⟩ _ _
  simp

theorem quad : StoreFree (read4 pc x y z w v j a k) := by
  rintro _ _ ⟨_,_,_,_,rfl⟩ _ _
  simp

theorem wait {odd} : StoreFree (observe pc x odd) := by
  rintro _ _ ⟨_,_,rfl⟩ _ _
  simp

theorem arrive : StoreFree (release pc x n) := by
  rintro _ _ ⟨_,rfl⟩ _ _
  simp

theorem endStep : StoreFree (L:=L) leave := by
  rintro _ _ rfl _ _
  simp

theorem fence {op} : StoreFree (L:=L) (fenceAt pc op) := by
  rintro _ _ rfl _ _
  simp

theorem meeting {g} : StoreFree (exchange e pc g) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩|⟨rfl,_⟩⟩ _ _ <;>
    simp [StepOut.fail,syncEvs,meetEv]

theorem wg {l} : StoreFree (Tile.adjust e pc l) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ _ _ <;>
    simp [StepOut.fail,syncEvs,meetEv]

theorem bar {id halt} : StoreFree (Prepare.named e pc id n halt) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ _ _ <;> cases halt <;>
    simp [StepOut.fail,syncEvs,barEvs,meetEv]

theorem tc {kind ops check} : StoreFree (tensor e pc a kind ops check) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ _ _ <;> simp [syncEvs,meetEv]

theorem tcDone {store} : StoreFree (tensorWait e pc store) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ _ _ <;> simp [StepOut.fail,syncEvs,meetEv]

theorem scaled {vec} : StoreFree (rescaled e pc a x vec v) := by
  rintro _ _ ⟨_,_,h⟩
  exact tc h

end StoreFree

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.StoreFree.scaled
