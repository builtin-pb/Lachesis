import Kernels.SparseAttention.HangItinerary

/-! # Erasing warp checkpoints yields the row-by-row mbarrier program -/

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {m I i j : Nat} {z : Job}

theorem ops_flatMap {α : Type} (xs : List α) (f : α → List Point) :
    ops (xs.flatMap f) = xs.flatMap (fun x => ops (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.flatMap_cons,ops_append,ih]

private theorem none {α : Type} (xs : List α) :
    xs.flatMap (fun _ => ([] : List MbOp)) = [] := by simp

theorem ops_opening (w : Nat) : ops (opening w) = [] := by
  unfold opening
  split_ifs <;> rfl

theorem ops_scale (moves : Bool) : ops (scale i j moves) = [] := by
  unfold scale
  split
  · rw [ops_flatMap]
    exact none _
  · rfl

private theorem ops_loop (js : List Nat) :
    ops (loop H t I js m) =
      js.flatMap (fun j => ops (beforeScale t (I+j) j ++ [afterScale t (I+j)])) := by
  induction js generalizing m with
  | nil => rfl
  | cons j js ih =>
    rw [loop,List.flatMap_cons,ops_append,ih]
    simp only [tile,ops_append,ops_scale,List.append_nil]

private theorem ops_batches (w e : Nat) (live : Bool) :
    ops ((List.range 4).flatMap (batch w e live)) = [] := by
  rw [ops_flatMap]
  by_cases h : w < 2 <;> cases live <;> simp only [batch,h,↓reduceIte,Bool.false_eq_true] <;>
    exact none _

theorem ops_softJob : ops (softJob H t z m) = softTicks t z := by
  unfold softJob
  rw [← List.singleton_append,ops_append,ops_append,ops_loop]
  unfold finish softTicks
  simp only [ops_append,ops_batches,List.append_nil,List.append_assoc]
  rfl

private theorem ops_soft (zs : List Job) : ops (soft H t zs m I) = zs.flatMap (softTicks t) := by
  induction zs generalizing m I with
  | nil => rw [soft]; split <;> rfl
  | cons z zs ih => rw [soft,List.flatMap_cons,ops_append,ops_softJob,ih]

theorem project (H : History k d) (t : Thread k) :
    ops (itinerary H t) = (work k H.runs t.1).flatMap (rowTicks t) := by
  rw [itinerary,ops_append,ops_opening,List.nil_append]
  unfold rowTicks other
  split_ifs <;> first
    | exact ops_soft _
    | exact ops_flatMap _ _
    | exact (none _).symm

end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.project
