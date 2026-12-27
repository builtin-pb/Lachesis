import Kernels.SparseAttention.Execution
import Proofs.Kit.Warp.Participants

/-! # The index of an offer on an issued path

Adapted from Kernels.GatedDelta.MeetIndex for the sparse launch.

A step past a failure still advances the counter precisely when its
record contains an offer. Thus no suffix after an offer can supply
a competing answer at that count. -/

namespace Lachesis.SparseAttention
open Front

open Classical in
noncomputable def meetIndex (rs : List Rec) : Nat :=
  (rs.filter fun r => decide (∃ l o ins, Warp.MeetR r l o ins)).length

theorem meetIndex_append (rs xs : List Rec) :
    meetIndex (rs ++ xs) = meetIndex rs + meetIndex xs := by
  simp only [meetIndex,List.filter_append,List.length_append]

open Classical in
theorem meetIndex_cons (r : Rec) (rs : List Rec) :
    meetIndex (r::rs) = (if ∃ l o ins, Warp.MeetR r l o ins then 1 else 0) + meetIndex rs := by
  unfold meetIndex
  simp only [List.filter_cons,decide_eq_true_eq]
  split <;> simp [Nat.add_comm]

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

private theorem issued_index {s z : TState Reg} {rs : List Rec}
    (issued : Issues (env k d t) s rs z) {i : Nat} {r : Rec} {l : Loc} {o : Offer} {ins : Offers}
    (at_ : rs[i]? = some r) (meet : Warp.MeetR r l o ins) :
    ∃ μ, l = Loc.meet t.1 (wp t) μ (s.meets + meetIndex (rs.take i)) := by
  induction rs generalizing s i with
  | nil => cases at_
  | cons a rs ih =>
    obtain ⟨b,step,tail⟩ := issued
    obtain ⟨count,site⟩ := Warp.next_meets step
    cases i with
    | zero =>
      obtain rfl := Option.some.inj at_
      obtain ⟨μ,_,h⟩ := site _ _ _ meet
      exact ⟨μ,h⟩
    | succ j =>
      obtain ⟨μ,h⟩ := ih tail (i := j) at_
      rw [List.take_succ_cons,meetIndex_cons,← Nat.add_assoc,← count]
      exact ⟨μ,h⟩

namespace History
variable (H : History k d)

theorem meet_index {i k' j c w μ m : Nat} {o : Offer} {ins : Offers}
    (h : ownAt H.runs t i k' j = some (.meet (.meet c w μ m) o ins)) :
    c = t.1.val ∧ w = wp t ∧ m = meetIndex ((H.runs t).take i) := by
  obtain ⟨z,issued⟩ := H.issued.1 t
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,eq⟩ := issued_index issued hr (l := .meet c w μ m) (o := o) (ins := ins) ⟨k',j,h⟩
  rw [show (env k d t).start.meets = 0 from rfl,Nat.zero_add] at eq
  obtain ⟨rfl,rfl,_,rfl⟩ := Loc.meet.inj eq
  exact ⟨rfl,rfl,rfl⟩

/-- An answer from an issued record at or after a first stop can only
target the stop count or a larger one. -/
theorem later_index {i k' j c w μ m : Nat} {o : Offer} {ins : Offers}
    (h : ownAt H.runs t i k' j = some (.meet (.meet c w μ m) o ins)) {p : Nat} (hp : p ≤ i) :
    meetIndex ((H.runs t).take p) ≤ m := by
  rw [(H.meet_index h).2.2]
  have pref : (H.runs t).take p <+: (H.runs t).take i := by
    have h : ((H.runs t).take i).take p <+: (H.runs t).take i := List.take_prefix ..
    simpa only [List.take_take,Nat.min_eq_left hp,Nat.min_eq_right hp] using h
  obtain ⟨rs,hr⟩ := pref
  rw [← hr,meetIndex_append]
  exact Nat.le_add_right _ _

end History
end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.History.meet_index
