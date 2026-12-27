import Kernels.SparseAttention.HangIssuer

/-! # Both gather paths credit the same transaction word -/

namespace Lachesis.SparseAttention.Progress.Course
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {m n p r s u i j I g e o seat : Nat} {ps : List Point} {q : Tree}
  {xs : List Nat}

private theorem complete (more : Course H t m ps q) :
    Course H t m (give n o e seat :: ps) (Tree.complete t.1 o e seat q) :=
  signal (by simp [Dry,Op.blocks]) more

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

private theorem packet {h : Nat} (side : h = 0 ∨ h = 1) (more : Course H t m ps q) :
    Course H t m ((List.range 16).map (half u i h) ++ ps)
      (Tree.gHalf k t.1 r j (i%3) u (4*h) (i/3) q) := by
  rcases side with rfl|rfl
  all_goals
    iterate 16 refine signal (by simp [Dry,tileRec]) ?_
    exact more

private theorem pay (more : Course H t m ps q) :
    Course H t m (credit k u r j i 0 ++ credit k u r j i 1 ++ ps)
      (Tree.gPay k t.1 r j (i%3) u (i/3) q) := by
  unfold Tree.gPay credit
  split
  · exact complete (complete more)
  · rw [List.append_assoc]
    exact packet (.inl rfl) (packet (.inr rfl) more)

private theorem gatherTile (more : Course H t m ps q) :
    Course H t m (gather k u r p (I+j) j ++ ps) (Tree.gTile k t.1 r p I u j q) := by
  dsimp only [Tree.gTile,Tree.gRead,Tree.gFree,gather]
  refine idle (fun _ _ h => nc h) ?_
  split
  · exact wait (wait (pay more))
  split
  · exact wait (wait (pay more))
  · exact wait (pay more)

private theorem gatherIssue (more : Course H t m ps q) :
    Course H t m (electedGather k u ⟨r,p,I⟩ ++ ps) (Tree.gIssue k t.1 r p I u q) := by
  dsimp only [Tree.gIssue,Tree.gDone,electedGather,Job.endTile]
  rw [List.append_assoc,List.append_assoc]
  refine batch (fun _ _ _ _ h => gatherTile h) ?_
  split
  · exact wait (arrive more)
  · exact arrive more

theorem barWarp {pc : Nat} (more : Course H t (m+1) ps q) :
    Course H t m (call n :: ps) (Tree.barWarp t pc q) :=
  fixedMeet (by simp) (by simp) more

private theorem gatherRows : Course H t m ((route k r p I xs).flatMap (gathers t))
    (Tree.gRows t (wp t-4) r p I xs) := by
  induction xs generalizing r p I m with
  | nil => exact exit
  | cons y ys ih =>
    rw [Tree.gRows,route,List.flatMap_cons]
    dsimp only [gathers,Tree.gElect]
    simp only [List.cons_append,List.append_assoc]
    refine nc (electedCall ?_)
    split
    · exact gatherIssue (barWarp (reply ih))
    · exact barWarp (reply ih)

theorem gatherLane : Course H t m (call 7 :: (work k H.runs t.1).flatMap (gathers t))
    (Tree.g t (tasks k H.runs t.1)) :=
  shuffle (param (param (param (param (param gatherRows)))))

theorem producers (hw : 4 ≤ wp t) {rest : Tree} :
    Course H t m (other t (work k H.runs t.1))
      (Tree.dispatch t (tasks k H.runs t.1) rest) := by
  rw [Tree.dispatch,ite_eq_right (by omega : ¬wp t < 4)]
  unfold other
  split
  · exact gatherLane
  unfold Tree.producers
  split
  · exact nine
  split
  · exact issues
  · exact copies

end Lachesis.SparseAttention.Progress.Course
#print axioms Lachesis.SparseAttention.Progress.Course.producers
