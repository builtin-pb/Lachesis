import Kernels.SparseAttention.GrantFinished
import Kernels.SparseAttention.HangBells

/-! # Where the output wait falls in the returning lane's itinerary -/

namespace Lachesis.SparseAttention.Grant
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {i j m I : Nat} {zs : List Job} {z : Job} {js : List Nat}

private theorem scale_none {b : Bool} :
    bells .all (scale i j b) = [] := by
  unfold scale
  split
  · simp [bells,List.filter_flatMap,show ∀ u, List.filter (sees .all) (strip i u) = []
      from fun _ => rfl]
  · rfl

private theorem tile_one (hw : wp t = 3) : (bells .all (tile H t i j m)).length = 1 := by
  rw [tile,bells_append,bells_append,scale_none,beforeScale,hw]
  split <;> rfl

private theorem loop_count (hw : wp t = 3) :
    (bells .all (loop H t I js m)).length = js.length := by
  induction js generalizing m with
  | nil => rfl
  | cons j js ih =>
    rw [loop,bells_append,List.length_append,tile_one hw,ih,List.length_cons,Nat.add_comm]

private theorem end_count (hw : wp t = 3) :
    (bells .all (Progress.finish H t z m)).length = 5 := by
  simp only [Progress.finish,bells_append,hw]
  cases H.ballot t.1 3 (m+1) <;> rfl

private theorem soft_count (hw : wp t = 3) :
    (bells .all (soft H t zs m I)).length = rounds k zs := by
  induction zs generalizing m I with
  | nil => rw [soft,ite_eq_left hw]; rfl
  | cons z zs ih =>
    have row : (bells .all (softJob H t z m)).length = tiles k z.r + 5 := by
      unfold softJob
      change (bells .all (loop H t z.I (List.range (tiles k z.r)) m ++
        Progress.finish H t z _)).length = _
      rw [bells_append,List.length_append,loop_count hw,end_count hw,List.length_range]
    rw [soft,bells_append,List.length_append,row,ih]
    change _ = rounds k zs + 5 + tiles k z.r
    omega

theorem bell_count (H : History k d) (hw : wp t = 3) :
    (bells .all (itinerary H t)).length = rounds k (work k H.runs t.1) := by
  simp only [itinerary,show wp t < 4 by omega,↓reduceIte,bells_append,List.length_append,
    soft_count hw]
  simp [hw,show bells .all (opening 3) = [] by rfl]

def received (k : KLaunch) (z : Job) :=
  Progress.wait (time (z.endTile k)+18) (229464+8*((z.endTile k-1)%3)) ((z.endTile k-1)/3+1)


def Stops (x : Point) (ps : List Point) : Prop :=
  ∃ as bs, ps = as ++ x :: bs ∧ bells .all bs ≠ []

variable {x : Point} {as bs : List Point}

theorem Stops.left (h : Stops x as) (bs : List Point) : Stops x (as ++ bs) := by
  obtain ⟨p,q,rfl,h⟩ := h
  exact ⟨p,q ++ bs,by simp,by simp [bells_append,h]⟩

theorem Stops.right (as : List Point) (h : Stops x bs) : Stops x (as ++ bs) := by
  obtain ⟨p,q,rfl,h⟩ := h
  exact ⟨as ++ p,q,by simp,h⟩

private theorem end_stop (hw : wp t = 3) : Stops (received k z) (Progress.finish H t z m) := by
  let e := z.endTile k
  let a := H.ballot t.1 (wp t) (m+1)
  refine ⟨[Progress.wait (time e+15) 229568 (z.p+1),bar (time e+16) .all,call (time e+17)],
    (List.range 4).flatMap (batch (wp t) e a) ++ reply k t.2 z,rfl,?_⟩
  rw [hw]
  cases a <;> intro h <;> cases h


private theorem soft_stop (hw : wp t = 3) (mem : z ∈ zs) :
    Stops (received k z) (soft H t zs m I) := by
  induction zs generalizing m I with
  | nil => cases mem
  | cons u us ih =>
    simp only [soft]
    rcases List.mem_cons.mp mem with h | h
    · subst u
      apply Stops.left
      unfold softJob
      exact Stops.right [_] (Stops.right _ (end_stop hw))
    · exact Stops.right _ (ih h)

theorem ends (hw : wp t = 3) (mem : z ∈ work k H.runs t.1) :
    Stops (received k z) (itinerary H t) := by
  simp only [itinerary,show wp t < 4 by omega,↓reduceIte]
  exact Stops.right _ (soft_stop hw mem)

end Lachesis.SparseAttention.Grant
#print axioms Lachesis.SparseAttention.Grant.ends
