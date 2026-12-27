import Kernels.SparseAttention.MmaProfileSites

/-! # Barrier and fence positions bracketing each matrix operation -/

namespace Lachesis.SparseAttention.Mma
open Front Lachesis.SparseAttention.Tree

def queryBarrier (rot : Bool) := if rot then 11 else 18
def copyDone (rot : Bool) := if rot then 17 else 38
def gatherBarrier (j u : Nat) := scoreAt j + halfAt j u
def scoreDone (j : Nat) := scoreAt j + (31+first j)

namespace Profile
variable {k : KLaunch} {t : Thread k} {rs : List Rec} {r p I i j u z : Nat}
    (w : Profile t rs r p I)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.maxSteps 160

private theorem initial {q : Tree} (hz : z < 39)
    (atZ : node (issueRow k t.1 r p I w.tail) z = q) : Soft.Site w.items z w.m q := by
  rw [←atZ]
  exact w.sites z (by unfold size; omega)

theorem queryExpect (rot : Bool) :
    Soft.Site w.items (queryBarrier rot) w.m
      (arrive t.1 (Box.qbar rot) p 0 (if rot then 8192 else 65536) .done) := by
  cases rot <;> exact w.initial (by decide) rfl

theorem queryWait (rot : Bool) :
    Soft.Site w.items (queryBarrier rot+1) w.m
      (wait t.1 (Box.qbar rot) (p+1) .done) := by
  cases rot <;> exact w.initial (by decide) rfl

theorem queryRelease (rot : Bool) :
    Soft.Site w.items (queryBarrier rot+2) w.m (fence (.thread .release .cta) .done) := by
  cases rot <;> exact w.initial (by decide) rfl

theorem queryAfter (rot : Bool) :
    Soft.Site w.items (queryBarrier rot+3) w.m (fence .tcAfter .done) := by
  cases rot <;> exact w.initial (by decide) rfl

theorem queryCommit (rot : Bool) :
    Soft.Site w.items (copyDone rot) w.m (commit t.1 (if rot then 229424 else 229416) p .done) := by
  cases rot <;> exact w.initial (by decide) rfl

theorem scoreWait (hj : j < tiles k r) :
    Soft.Site w.items (scoreAt j) w.m (wait t.1 229544 (I+j) .done) :=
  w.scoreSite (z := 0) hj (by omega) (fun _ => rfl)

theorem scoreAfter (hj : j < tiles k r) :
    Soft.Site w.items (scoreAt j+1) w.m (fence .tcAfter .done) :=
  w.scoreSite hj (by omega) (fun _ => rfl)

theorem rotaryWait (hj : j < tiles k r) :
    Soft.Site w.items (scoreAt j+2) w.m (wait t.1 229536 (I+j+1) .done) :=
  w.scoreSite hj (by omega) (fun _ => rfl)

theorem rotaryProxy (hj : j < tiles k r) :
    Soft.Site w.items (scoreAt j+3) w.m (fence (.proxy (.sp .shared)) .done) :=
  w.scoreSite hj (by omega) (fun _ => rfl)

theorem rotaryRelease (hj : j < tiles k r) :
    Soft.Site w.items (scoreAt j+4) w.m (fence (.thread .release .cta) .done) :=
  w.scoreSite hj (by omega) (fun _ => rfl)

theorem rotaryAfter (hj : j < tiles k r) :
    Soft.Site w.items (scoreAt j+5) w.m (fence .tcAfter .done) :=
  w.scoreSite hj (by omega) (fun _ => rfl)

theorem rotaryCommit (hj : j < tiles k r) :
    Soft.Site w.items (scoreAt j+8) w.m (commit t.1 229456 (I+j) .done) :=
  w.scoreSite hj (by omega) (fun _ => rfl)

theorem mainWait :
    Soft.Site w.items (scoreAt 0+9) w.m (wait t.1 229416 (p+1) .done) :=
  w.scoreSite (by have := two_le_tiles k r; omega) (by omega) (fun _ => rfl)

theorem gatherExpect (hj : j < tiles k r) (hu : u < 2) :
    Soft.Site w.items (gatherBarrier j u) w.m
      (arrive t.1 (229488+16*((I+j)%3)+8*u) ((I+j)/3) 0 32768 .done) := by
  unfold gatherBarrier
  refine w.scoreSite hj (by unfold halfAt; omega) ?_
  intro tail
  cases j <;> interval_cases u <;> rfl

theorem gatherWait (hj : j < tiles k r) (hu : u < 2) :
    Soft.Site w.items (gatherBarrier j u+1) w.m
      (wait t.1 (229488+16*((I+j)%3)+8*u) ((I+j)/3+1) .done) := by
  rw [gatherBarrier,Nat.add_assoc]
  refine w.scoreSite hj (by unfold halfAt; omega) ?_
  intro tail
  cases j <;> interval_cases u <;> rfl

theorem gatherAfter (hj : j < tiles k r) (hu : u < 2) :
    Soft.Site w.items (gatherBarrier j u+2) w.m (fence .tcAfter .done) := by
  rw [gatherBarrier,Nat.add_assoc]
  refine w.scoreSite hj (by unfold halfAt; omega) ?_
  intro tail
  cases j <;> interval_cases u <;> rfl

theorem scoreCommit (hj : j < tiles k r) :
    Soft.Site w.items (scoreDone j) w.m (commit t.1 (229432+8*((I+j)%3)) ((I+j)/3) .done) := by
  unfold scoreDone
  refine w.scoreSite hj (by omega) ?_
  intro tail
  cases j <;> rfl

theorem valueWait (hj : j < tiles k r) :
    Soft.Site w.items (valueAt (tiles k r) j) w.m (wait t.1 229552 (I+j+1) .done) :=
  w.valueSite (z := 0) hj (by decide) (fun _ => rfl)

theorem valueRelease (hj : j < tiles k r) :
    Soft.Site w.items (valueAt (tiles k r) j+1) w.m (fence (.thread .release .cta) .done) :=
  w.valueSite hj (by decide) (fun _ => rfl)

theorem valueAfter (hj : j < tiles k r) :
    Soft.Site w.items (valueAt (tiles k r) j+2) w.m (fence .tcAfter .done) :=
  w.valueSite hj (by decide) (fun _ => rfl)

theorem valueCommit (hj : j < tiles k r) :
    Soft.Site w.items (valueAt (tiles k r) j+11) w.m
      (commit t.1 (229464+8*((I+j)%3)) ((I+j)/3) .done) :=
  w.valueSite hj (by decide) (fun _ => rfl)

end Profile
end Lachesis.SparseAttention.Mma
