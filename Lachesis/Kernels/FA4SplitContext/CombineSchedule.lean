import Kernels.FA4SplitContext.CombineCertificate
import Kernels.FA4SplitContext.W15CountRank

/-! # A common number of rendezvous in each CTA

The number depends on the request. Padding blocks see only the
eight meetings of the scan. Once the second barrier issues, there
are no warp or CTA waits in the ring loop, even on a zero-weight
iteration. -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {t u : S.Thread} {p f a : Launched}
  {H : History c S p f a} {i j b k m n : Nat} {z : State}
  {P : Lane H t b z} {xs : List (Entry Location)} {x : Entry Location} {R : Replies}

theorem Role.one (role : Role H t i x) : x.meets ≤ 1 := by
  cases role with
  | log _ _ _ h | out _ _ h => rw [h]; exact Nat.zero_le _
  | usual r => cases r <;> first | exact Nat.zero_le _ | exact le_refl 1

theorem Route.lookup (q : Route H t n xs) (hm : m < meetings xs) :
    ∃ j x, xs[j]? = some x ∧ meetings (xs.take j) = m ∧ x.meets = 1 := by
  refine W15.ordinal ?_ hm
  intro x hx
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hx
  exact (q.role hj).one

theorem meet_lt (hx : xs[j]? = some x) (one : x.meets = 1) :
    meetings (xs.take j) < meetings xs := by
  have h := W15.before_meet hx (List.getElem?_eq_some_iff.mp hx).1
  rwa [List.take_length,one] at h

theorem meet_index {y} (hx : xs[i]? = some x) (one : x.meets = 1)
    (hy : xs[j]? = some y) (one' : y.meets = 1)
    (eq : meetings (xs.take i) = meetings (xs.take j)) : i = j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · have := W15.before_meet hx lt; omega
  · exact eq
  have := W15.before_meet hy gt; omega

private theorem balance (xs : List (Entry Location)) (j : Nat) :
    meetings xs = meetings (xs.take j) + meetings (xs.drop j) := by
  rw [←meeting_append,List.take_append_drop]

theorem second_number (F : Frame H) (G : Supply H) (U : H.Units) (A : Active c t b) :
    meetings ((trace t c p a b (expected H t b)).take (secondBar t c p a b)) = scanCount b+16 := by
  obtain ⟨_,⟨Q⟩⟩ := lane H A
  let R := expected H t b
  have start := balance (trace t c p a b R) (firstBar t c p a b+17)
  have stop := balance (trace t c p a b R) (secondBar t c p a b)
  have empty : meetings (posts R t c p b) = 0 := by
    unfold posts
    split <;> rfl
  rw [shape_posts,meeting_append,empty,Nat.zero_add] at start
  rw [after_posts] at stop
  have h : meetings ((trace t c p a b R).take (firstBar t c p a b+17)) = scanCount b+16 :=
    (synced F G U b (i:=15) le_rfl t _ A Q).count
  rw [h] at start
  exact Nat.add_right_cancel (stop.symm.trans start)

private theorem zeroes (h : ∀ x ∈ xs, x.meets = 0) : meetings xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x.meets + meetings xs = 0
    rw [h x (by simp),ih (fun y hy => h _ (List.mem_cons_of_mem _ hy)),Nat.zero_add]

theorem after_quiet (small : R.trips (c.count b) ≤ 9)
    (gt : secondBar t c p a b < i) (hx : (trace t c p a b R)[i]? = some x) : x.meets = 0 := by
  rcases Nat.eq_or_lt_of_le gt with rfl|later
  · cases Option.some.inj (hx.symm.trans index_read)
    rfl
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le later
  rw [← List.getElem?_drop,pipeline_drop small] at hx
  rcases List.mem_append.mp (List.mem_of_getElem? hx) with h|h
  · obtain ⟨_,h⟩ := List.mem_iff_getElem?.mp h
    obtain ⟨_,_,site⟩ := strip_site h
    cases site with
    | issue _ _ e | commitStep _ e | waitStep _ e | weight _ e | vector _ _ e => subst x; rfl
  simp only [closing,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> rfl

theorem total_meets (F : Frame H) (G : Supply H) (U : H.Units) (A : Active c t b) :
    meetings (trace t c p a b (expected H t b)) = scanCount b+17 := by
  rw [balance _ (secondBar t c p a b+1),more second_index,second_number F G U A]
  have quiet : meetings ((trace t c p a b (expected H t b)).drop (secondBar t c p a b+1)) = 0 := by
    apply zeroes
    intro x hx
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hx
    rw [List.getElem?_drop] at hj
    exact after_quiet (trips_small H _ _) (by omega) hj
  rw [quiet,Nat.add_zero]
  rfl

theorem Route.neighbor (q : Route H t n xs) (F : Frame H) (G : Supply H) (U : H.Units)
    (hu : u.1.val = 2) (ux : u.2.1.val = t.2.1.val) :
    ∃ ys, Route H u n ys ∧ meetings ys = meetings xs := by
  cases q with
  | active A =>
    have B := A.peer (u:=u) (hu.trans A.third.symm) ux
    exact ⟨_,.active B,(total_meets F G U B).trans (total_meets F G U A).symm⟩
  | pad ht ended =>
    refine ⟨_,.pad hu (by omega),?_⟩
    exact Nat.add_left_cancel ((CScan.back_script H hu).total.trans (CScan.back_script H ht).total.symm)

end Lachesis.FA4SplitContext.Combine
