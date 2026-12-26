import Kernels.TopkMask.LaneOrdinal

/-! # Every earlier meeting has a completed arrival

A completed event brings all earlier records into the admitted graph.
In each earlier meeting a failed agreement would already have left a
failure.
-/

namespace Lachesis.TopkMask.Lane
open Front Exec Classical
variable {S : Launches} {t : S.Thread} {m pc i k : Nat} {r : Record}
    {H : History S} {e : H.E} {x : Ev (Option Nat × Loc)} {sites : S.Thread → Nat → Nat}

def Previous (H : History S) (t : S.Thread) (i : Nat) : Prop :=
  ∀ {j k a y}, j < i → ownAt H.runs t j k a = some y →
    ∃ e, H.X.ev e = .own t (t,j) k y

theorem Previous.event (he : H.X.ev e = .own t (t,i) k x) : Previous H t i :=
  fun lt => H.earlier he (.inl lt)

private theorem count_before {rs : List Record} (lt : m < count rs i) :
    ∃ j < i, count rs j = m ∧ ∃ r, rs[j]? = some r ∧ exchanges r := by
  induction i with
  | zero => simp [count] at lt
  | succ i ih =>
    by_cases h : m < count rs i
    · obtain ⟨j,lj,hj⟩ := ih h
      exact ⟨j,by omega,hj⟩
    cases hr : rs[i]? with
    | none => exact (h (by simpa only [count,List.take_add_one,hr,Option.toList_none,
        List.append_nil] using lt)).elim
    | some r =>
      rw [count_succ hr] at lt
      split at lt
      · exact ⟨i,by omega,by omega,_,hr,by assumption⟩
      · omega

private theorem Aligned.prior (h : Aligned H sites) (pr : Previous H t i)
    (lt : m < count (H.runs t) i) :
    ∃ j < i, ∃ z, (H.runs t)[j]? = some z ∧ Meeting t m (sites t m) z ∧
      (z.own[1]?).bind (·[0]?) ≠ some .fail := by
  obtain ⟨j,hj,ord,r,hr,l,o,y,c,d,ho⟩ := count_before lt
  have v : ownAt H.runs t j c d = some (.meet l o y) := by rw [ownAt,hr]; exact ho
  obtain ⟨_,hv⟩ := pr hj v
  obtain ⟨n,z,hz,hm⟩ := h.locate hv (.inr ⟨_,_,_,rfl⟩)
  have hn : n = m := (index_of_meet hz hm.rendezvous).symm.trans ord
  subst n
  refine ⟨j,hj,z,hz,hm,?_⟩
  intro hf
  have fail : ownAt H.runs t j 1 0 = some .fail := by rw [ownAt,hz]; exact hf
  obtain ⟨_,hf⟩ := pr hj fail
  exact h.clean hf

theorem Aligned.earlier (h : Aligned H sites) (pr : Previous H t i)
    (lt : m < count (H.runs t) i) :
    ∃ a j v, H.X.ev a = .own t (t,j) 0 (.acc ⟨[(S.prog.env t).meet full m],
      .rmw .weak .rendezvousArrive none v⟩) := by
  obtain ⟨j,hj,z,hz,hm,clean⟩ := h.prior pr lt
  have arr : ∃ v, ownAt H.runs t j 0 1 = some (.acc ⟨[(S.prog.env t).meet full m],
        .rmw .weak .rendezvousArrive none v⟩) := by
    rw [ownAt,hz,Option.bind_some]
    cases hm with
    | bar _ y =>
      by_cases yes : Bar.agrees (sites t m) y = true
      · rw [ite_eq_left yes]
        exact ⟨_,rfl⟩
      · rw [ite_eq_right yes] at clean
        exact (clean rfl).elim
    | shuffle _ rep =>
      cases rep with
      | mismatch => exact (clean rfl).elim
      | returned | missing => exact ⟨_,rfl⟩
  obtain ⟨v,hv⟩ := arr
  obtain ⟨a,ea⟩ := pr hj hv
  exact ⟨a,j,v,ea⟩

theorem Aligned.earlier_cta (h : Aligned H sites) (pr : Previous H t i)
    (lt : m < count (H.runs t) i) (line : IsBar (sites t m)) :
    ∃ a j y, H.X.ev a = .own t (t,j) 2 y ∧ H.barAt t j ∧
      H.barIndex t j = barriersBefore (sites t) m := by
  obtain ⟨j,hj,z,hz,hm,clean⟩ := h.prior pr lt
  cases hm with
  | shuffle no _ => exact (no line).elim
  | bar _ v =>
    by_cases yes : Bar.agrees (sites t m) v = true
    · rw [ite_eq_left yes] at hz
      have arr : ownAt H.runs t j 2 0 = some (.acc ⟨[(S.prog.env t).bar 0],
          .rmw (.strong (.relaxed,.release) .cta) (.bar (0,none) 0 1024 1) none (v.own 2)⟩) := by
        rw [ownAt,hz]; rfl
      obtain ⟨a,ea⟩ := pr hj arr
      exact ⟨a,j,_,ea,⟨_,_,_,hz⟩,h.index ea hz⟩
    · rw [ite_eq_right yes] at clean
      exact (clean rfl).elim

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.Aligned.earlier
#print axioms Lachesis.TopkMask.Lane.Aligned.earlier_cta
