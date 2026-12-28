import Kernels.FA4SplitContext.CombinePoint

/-! # How a prefix identifies the next warp meeting

Any later meeting is ordered after this one, and any earlier meeting
has smaller ordinal. Only the entry at the given index can supply an
offer to a peer. A floating operand is read from that offer itself.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare

variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k n l m pc : Nat} {z : State}
  {es : List (Entry (Option Nat × Loc))} {x : Entry (Option Nat × Loc)}
  {r : StepOut (Option Nat × Loc)} {o : Offer} {ins : Offers}
  {P : Path H t es z n} {values : Nat → Nat}

def Past (P : Path H t es z n) (j m : Nat) :=
  ∀ ⦃i l⦄, Point P i l → l < j → ∀ ⦃k d q o ins⦄,
    ownAt H.runs t i k d = some (.meet ((S.prog.env t).meet full q) o ins) → q < m

structure Seat (P : Path H t es z n) (j m pc : Nat) (values : Nat → Nat) : Prop where
  ready : Checked P j
  past : Past P j m
  offer : ∀ ⦃i⦄, Point P i j → ∀ ⦃r⦄, (H.runs t)[i]? = some r →
    Report (S.prog.env t) m pc values r ∧
    ∀ ⦃k d q o ins⦄, ownAt H.runs t i k d = some (.meet ((S.prog.env t).meet full q) o ins) →
      q = m ∧ o = ⟨pc,values (S.prog.env t).lane⟩

theorem Seat.identify (s : Seat P j m pc values) {d}
    (hit : ownAt H.runs t i k d = some (.meet ((S.prog.env t).meet full m) o ins))
    (seen : ∃ e : H.E, ∃ stage y, H.X.ev e = .own t (t,i) stage y) :
    o = ⟨pc,values (S.prog.env t).lane⟩ := by
  obtain ⟨r,hr,raw⟩ := Option.bind_eq_some_iff.mp (id hit)
  obtain ⟨e,stage,y,ev⟩ := seen
  have eq (later : j < P.done.length) : i ≤ P.along.pos j := by
    obtain ⟨a,ha,_,_⟩ := action P (List.getElem?_eq_getElem later)
    obtain ⟨v,first,_⟩ := (s.offer (.inl ⟨later,rfl⟩) ha).1
    by_contra! lt
    have at_ : ownAt H.runs t (P.along.pos j) 0 0 = some
        (.meet ((S.prog.env t).meet full m) ⟨pc,values (S.prog.env t).lane⟩ v) := by
      rw [ownAt,ha]
      exact first
    exact (Nat.lt_irrefl _ (ordered H at_ hit lt))
  have le : i ≤ P.pre.length := by
    by_contra! lt
    have past := s.ready.later ev lt
    rcases past.eq_or_lt with rfl|later
    · have small := lt.trans (List.getElem?_eq_some_iff.mp hr).1
      have hq := List.getElem?_eq_getElem small
      obtain ⟨v,first,_⟩ := (s.offer (.inr ⟨rfl,rfl⟩) hq).1
      have at_ : ownAt H.runs t P.pre.length 0 0 = some
          (.meet ((S.prog.env t).meet full m) ⟨pc,values (S.prog.env t).lane⟩ v) := by
        rw [ownAt,hq]
        exact first
      exact Nat.lt_irrefl _ (ordered H at_ hit lt)
    obtain ⟨_,_,small,_⟩ := action P (List.getElem?_eq_getElem later)
    exact lt.not_ge ((eq later).trans small.le)
  obtain ⟨l,_,pt,_⟩ := at_point P le hr (by rintro rfl; simp at raw)
  rcases Nat.lt_trichotomy l j with before|rfl|later
  · exact (Nat.lt_irrefl _ (s.past pt before hit)).elim
  · exact ((s.offer pt hr).2 hit).2
  have lt : j < P.done.length := by unfold Point at pt; omega
  exact ((eq lt).not_gt ((Point.order (P:=P) (.inl ⟨lt,rfl⟩) pt).mpr later)).elim

theorem Seat.past_next (s : Seat P j m pc values) : Past P (j+1) (m+1) := by
  intro i l pt h k d q o ins hit
  rcases (Nat.lt_succ_iff.mp h).eq_or_lt with rfl|before
  · obtain ⟨r,hr,_⟩ := Option.bind_eq_some_iff.mp (id hit)
    obtain ⟨rfl,_⟩ := (s.offer pt hr).2 hit
    exact Nat.lt_succ_self _
  exact Nat.lt_succ_of_lt (s.past pt before hit)

end Lachesis.FA4SplitContext.Combine
