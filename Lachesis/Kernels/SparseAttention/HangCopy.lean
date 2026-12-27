import Kernels.SparseAttention.HangRules
import Kernels.SparseAttention.HangItinerary

/-! # Checkpoints for the mask, scheduler and rotary producers -/

namespace Lachesis.SparseAttention.Progress.Course
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {m n p r l i j I raw seat : Nat} {ps : List Point} {q : Tree}
  {xs : List Nat}

theorem param {o w : Nat} (more : Course H t m ps q) : Course H t m ps (Tree.param k o w q) :=
  read fun _ _ => more

theorem idle {α : Type} {f : α → Tree → Tree} {us : List α}
    (step : ∀ u q, Course H t m ps q → Course H t m ps (f u q))
    (more : Course H t m ps q) : Course H t m ps (us.foldr f q) := by
  induction us with
  | nil => exact more
  | cons u _ ih => exact step u _ ih

theorem reply (more : Course H t m ps q) :
    Course H t m (Progress.reply k seat ⟨r,p,I⟩ ++ ps) (Tree.response t.1 p seat raw q) :=
  wait (read fun _ _ => arrive more)

private theorem maskTiles (more : Course H t m ps q) :
    Course H t m ((List.range n).flatMap (fun a => mask (ln t) (i+a)) ++ ps)
      (Tree.maskTiles t r q i j n) := by
  induction n generalizing i j with
  | zero => exact more
  | succ n ih =>
    rw [Tree.maskTiles,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,List.append_assoc]
    have eq : (fun a => mask (ln t) (i+a.succ)) =
        (fun a => mask (ln t) (i+1+a)) := by
      funext a
      congr 1
      omega
    rw [eq]
    exact nc (wait (store (arrive (ih (i := i+1) (j := j+1)))))

theorem maskRows : Course H t m ((route k r p I xs).flatMap (masks k (ln t)))
    (Tree.maskRows t r p I xs) := by
  induction xs generalizing r p I with
  | nil => exact exit
  | cons u xs ih =>
    rw [Tree.maskRows,route,List.flatMap_cons,masks,List.append_assoc]
    exact nc (maskTiles (reply ih))

theorem schedule : Course H t m ((route k r p I xs).flatMap (scheduler k))
    (Tree.scheduler k t.1 r p xs) := by
  induction xs generalizing r p I with
  | nil => exact exit
  | cons u xs ih =>
    rw [Tree.scheduler,route,List.flatMap_cons,scheduler]
    refine nc (wait (fence (issue rfl rfl ?_ (arrive (reply ih)))))
    rintro _ v _ rfl
    exact ⟨_,rfl⟩

theorem nine : Course H t m
    (if ln t < 8 then (work k H.runs t.1).flatMap (masks k (ln t))
     else if ln t = 8 then (work k H.runs t.1).flatMap (scheduler k) else [])
    (Tree.warpNine t (tasks k H.runs t.1)) := by
  unfold work Tree.warpNine
  split
  · exact param (param (param (param (param maskRows))))
  split
  · exact param schedule
  · exact exit

private theorem rotaryTile (more : Course H t m ps q) :
    Course H t m (rotary l p (I+i) i ++ ps) (Tree.rotaryTile k t.1 r l p I i q) := by
  have cont : Course H t m (give (time (I+i)+102) 229536 (I+i) l :: ps)
      (Tree.fence (.proxy (.sp .shared))
        (Tree.rotaryCopies k t.1 r l i (Tree.rotaryArrive t.1 (I+i) l q))) :=
    fence (idle (fun _ _ h => record (by simp [Dry]) h) (signal (by simp [Dry]) more))
  unfold Tree.rotaryTile Tree.rotarySlots rotary
  refine idle (fun _ _ more => nc more) ?_
  split
  · exact wait (wait cont)
  · exact wait cont

private theorem rotaryRows : Course H t m ((route k r p I xs).flatMap (rotaries k l))
    (Tree.rotaryRows k t.1 l r p I xs) := by
  induction xs generalizing r p I with
  | nil => exact exit
  | cons u xs ih =>
    rw [Tree.rotaryRows,route,List.flatMap_cons,rotaries,List.append_assoc]
    refine nc (batch ?_ (reply ih))
    exact fun _ _ _ _ cont => rotaryTile cont

theorem copies : Course H t m ((work k H.runs t.1).flatMap (rotaries k (t.2.val-320)))
    (Tree.rotary t (tasks k H.runs t.1)) :=
  param (param (param (param (param (param (param rotaryRows))))))

end Lachesis.SparseAttention.Progress.Course
#print axioms Lachesis.SparseAttention.Progress.Course.nine
#print axioms Lachesis.SparseAttention.Progress.Course.copies
