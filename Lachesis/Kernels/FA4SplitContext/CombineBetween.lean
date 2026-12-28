import Kernels.FA4SplitContext.CombineEpoch
import Kernels.FA4SplitContext.CombineSeries
import Kernels.FA4SplitContext.CombinePosts

/-! # The records between the two block arrivals -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k n l m b pc : Nat} {z : State}
  {R : Replies} {x : Entry Location} {r : Record} {P : Path H t (trace t c p a b R) z 790}

theorem second_gt (t : S.Thread) (c : Call) (p a : Launched) (b : Nat) :
    firstBar t c p a b + 17 < secondBar t c p a b := by
  unfold secondBar
  split <;> omega

theorem middle
    (lo : firstBar t c p a b < i) (hi : i < secondBar t c p a b)
    (hx : (trace t c p a b R)[i]? = some x) :
    Shared.Quiet t x ∨
    (i = firstBar t c p a b + 17 ∧ x = weightStore R t (c.count b)) ∨
    (t.2.2.val%32 = 0 ∧ i = firstBar t c p a b + 18 ∧ x = indexStore R t (c.count b)) ∨
    (t.2.2.val%32 = 0 ∧ i = firstBar t c p a b + 19 ∧ x = lseStore R t c p b) := by
  rcases lt_or_ge i (firstBar t c p a b+17) with early|large
  · left
    rcases (show firstBar t c p a b+1 ≤ i from lo).eq_or_lt with rfl|gt
    · cases Option.some.inj (read_index.symm.trans hx)
      rintro _ _ ⟨_,rfl⟩
      exact ⟨by simp,by simp [Op.writes],by simp⟩
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show firstBar t c p a b + 2 ≤ i from gt)
    rw [series_entry _ _ _ _ _ _ (by omega)] at hx
    exact series_quiet _ _ _ _ x (List.mem_of_getElem? hx)
  exact .inr (post_at large hi hx)

theorem middle_short (pt : Point P i j)
    (lo : firstBar t c p a b < j) (hi : j < secondBar t c p a b)
    (hr : (H.runs t)[i]? = some r) : r.own.length < 4 := by
  have small : j < (trace t c p a b R).length :=
    lt_trans hi (List.getElem?_eq_some_iff.mp second_index).1
  let x := (trace t c p a b R)[j]
  have hx : (trace t c p a b R)[j]? = some x := List.getElem?_eq_getElem small
  have s := pt.shape hx hr
  rcases middle lo hi hx with quiet|⟨_,eq⟩|⟨_,_,eq⟩|⟨_,_,eq⟩
  · exact (quiet s).short
  · rw [eq] at s
    obtain ⟨_,_,rfl⟩ := s
    simp
  · rw [eq] at s
    cases s
    simp
  rw [eq] at s
  obtain ⟨_,_,rfl⟩ := s
  simp

theorem second_through (checked : Checked P (secondBar t c p a b)) {e : H.E} {y}
    (ev : H.X.ev e = .own t (t,i) k y) (bar : H.barAt t i) (tag : 0 < H.barIndex t i) :
    Through P i (secondBar t c p a b) := by
  rcases le_or_gt i P.pre.length with le|lt
  · obtain ⟨pc,m,v,hr⟩ := bar
    obtain ⟨j,x,pt,_⟩ := at_point P le hr (by simp [Dispatch.Bar.arrival,syncEvs])
    apply pt.through
    by_contra! small
    have large : firstBar t c p a b < j :=
      lt_of_not_ge fun early => tag.ne' (before_round pt early)
    exact (by decide : ¬4 < 4) (middle_short pt large small hr)
  have len := checked.later ev lt
  refine ⟨len,?_⟩
  intro j hj
  obtain ⟨_,_,sm,_⟩ := action P (List.getElem?_eq_getElem (hj.trans_le len))
  exact sm.trans lt

theorem after_second (ht : t.1.val = 2)
    (lt : secondBar t c p a b < P.done.length)
    (past : P.along.pos (secondBar t c p a b) < i) : 1 < H.barIndex t i := by
  have front : firstBar t c p a b < secondBar t c p a b :=
    (Nat.le_add_right _ _).trans_lt (second_gt ..)
  exact (show 1 ≤ _ from after_first ht (front.trans lt) (P.along.strict front)).trans_lt
    (H.barIndex_lt t (arrival_of ht lt second_index).1 past)

end Lachesis.FA4SplitContext.Combine
