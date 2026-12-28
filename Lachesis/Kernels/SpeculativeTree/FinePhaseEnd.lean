import Kernels.SpeculativeTree.FinePhaseFront
import Kernels.SpeculativeTree.FinePhaseGather
import Kernels.SpeculativeTree.FineExit
import Kernels.SpeculativeTree.FineAtomic
import Kernels.SpeculativeTree.FineMaximum

/-! # Replies after the exclusive scan -/

namespace Lachesis.SpeculativeTree.Fine
open Front
open FinalShared (dynName read)
variable {S : Launches} {t : S.Thread} {x : Batch} {c m : Nat}

def edgeAllow (x : Batch) (t : S.Thread) (c : Nat) :=
  checkOffers (fun _ => none) fun r => ∀ v, r = flagRead t v →
    v = .num (back x t.2.1.val c (t.2.2.val-1))

theorem edgeOK : EdgeReads (S:=S) x t c (edgeAllow (S:=S) x t c) := by
  refine ⟨?_,checkedBar rfl⟩
  intro _ v
  change (∀ w, flagRead t v = flagRead t w → w = _) ↔ _
  constructor
  · exact fun h => h v rfl
  · rintro rfl w e; cases e; rfl

def candidateAllow (x : Batch) (t : S.Thread) (c : Nat) :=
  checkOffers (fun pc => if pc = 611 then some (proposes x t.2.1.val c (t.2.2.val/32)) else none)
    (oneRead (S:=S) t dynName 2048 (index x t.2.1.val))

theorem candidateOK : CandidateReads (S:=S) x t c (candidateAllow (S:=S) x t c) :=
  ⟨fun v => oneRead_iff _ _ _ v,checkedOffers rfl,checkedBar rfl⟩

def maximumAllow (x : Batch) (t : S.Thread) (c : Nat) :=
  checkOffers (fun _ => none) (gatherAllow (S:=S) t (warpLatest x t.2.1.val c))

theorem maximumOK : MaximumReads (S:=S) x t c (maximumAllow (S:=S) x t c) :=
  ⟨fun _ => gatherOK _,checkedBar rfl⟩

def lastValues (x : Batch) (b : Nat) (name : String) (off : Nat) :=
  if name = dynName ∧ off = 2048 then some (index x b)
  else if name = dynName ∧ off = 2052 then some (fallback x b)
  else none

def exitAllow (x : Batch) (t : S.Thread) :=
  checkOffers (fun _ => none) (scalarAllow (lastValues x t.2.1.val))

theorem exitOK : ExitReads (S:=S) x t m (exitAllow x t) :=
  ⟨checkedBar rfl,fun v => scalarOK (t:=t) (expected:=lastValues x t.2.1.val)
      (name:=dynName) (off:=2048) rfl v,
    fun _ v => scalarOK (t:=t) (expected:=lastValues x t.2.1.val)
      (name:=dynName) (off:=2052) rfl v,
    fun p v => scalarParam (t:=t) (lastValues x t.2.1.val) p v⟩

end Lachesis.SpeculativeTree.Fine
