import Kernels.SparseAttention.HangSoftOrder

/-! # Strict order on the entire itinerary -/

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {r p I m a b : Nat} {xs : List Nat} {ps qs : List Point}

private def From (a : Nat) (ps : List Point) : Prop :=
  ps.Pairwise (fun x y => x.rank < y.rank) ∧ ∀ x ∈ ps, a ≤ x.rank

private theorem From.prepend (x : Window a b ps) (y : From b qs) (le : a ≤ b) :
    From a (ps ++ qs) := by
  refine ⟨List.pairwise_append.mpr ⟨x.1,y.1,?_⟩,?_⟩
  · exact fun u hu v hv => lt_of_lt_of_le (x.2 _ hu).2 (y.2 _ hv)
  · intro u hu
    rcases List.mem_append.mp hu with h|h
    · exact (x.2 _ h).1
    · exact le.trans (y.2 _ h)

private theorem rows {f : Job → List Point}
    (one : ∀ z, Window (time z.I+42) (time (z.endTile k)+42) (f z)) :
    From (time I+42) ((route k r p I xs).flatMap f) := by
  induction xs generalizing r p I with
  | nil => simp [route,From]
  | cons raw xs ih =>
    rw [route,List.flatMap_cons]
    exact From.prepend (one _) ih (by simp only [Job.endTile,time]; omega)

private theorem softRows : From (time I+42) (soft H t (route k r p I xs) m I) := by
  induction xs generalizing r p I m with
  | nil => rw [route,soft]; split <;> simp [From,call]
  | cons raw xs ih =>
    rw [route,soft]
    exact From.prepend Window.softRow ih (by simp only [Job.endTile,time]; omega)

private theorem lower (h : From (time 0+42) ps) : From 7 ps :=
  ⟨h.1,fun _ hx => le_trans (by decide : 7 ≤ time 0+42) (h.2 _ hx)⟩

private theorem first (h : From (time 0+42) ps) : From 7 (call 7 :: ps) :=
  From.prepend (ps := [call 7]) (by simp [Window,call,time]) h (by decide)

private theorem others : From 7 (other t (work k H.runs t.1)) := by
  unfold other work
  split
  · exact first (rows (fun _ => Window.gatherJob))
  split
  · split
    · exact lower (rows (k := k) (fun _ => Window.maskJob))
    split
    · exact lower (rows (k := k) (fun _ => Window.schedulerJob))
    · simp [From]
  split
  · apply first
    split
    · exact rows (k := k) (fun _ => Window.issueJob)
    · simp [From]
  exact lower (rows (k := k) (fun _ => Window.rotaryJob))

theorem ordered (H : History k d) (t : Thread k) :
    (itinerary H t).Pairwise (fun x y => x.rank < y.rank) := by
  have intro_ : Window 0 7 (opening (wp t)) := by
    unfold opening
    split_ifs <;> simp [Window,bar,call]
  have tail : From 7 (if wp t < 4 then soft H t (work k H.runs t.1) (initialMeetings t) 0
      else other t (work k H.runs t.1)) := by
    split
    · exact lower softRows
    · exact others
  exact (From.prepend intro_ tail (by decide)).1

end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.ordered
