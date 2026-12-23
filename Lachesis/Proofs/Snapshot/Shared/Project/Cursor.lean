import Proofs.Snapshot.Shared.Project.Pending

/-!
# Progress in one live cluster

Choose a record boundary for each lane. Earlier thread events and
their units must be done. No assumption is made on events after
this boundary. The two implications are deliberately one-way.
-/
namespace Lachesis.Project.Stall
open Flow

variable {Th Cta Clu L : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L Nat} (c : Stall P) {t : Th} {i j k : Nat}

structure Cursor (t : Th) (i : Nat) : Prop where
  bound : i ≤ (c.runs t).length
  earlier : ∀ ⦃j k l v⦄, j < i → ownAt c.runs t j k l = some v →
    ∃ e, c.label e = .own t j k l
  why : c.Waiting t i ∨ i = (c.runs t).length ∧
    Exited (P.env t) ((c.tape t).st (c.runs t).length)

theorem at_wait (wait : c.Waiting t i) : c.Cursor t i := by
  refine ⟨(c.record wait).le,?_,.inl wait⟩
  obtain ⟨b,_,_,hb,pos⟩ := wait
  intro j k l v lt old
  obtain ⟨e,p,_⟩ := c.prior hb pos (.inl lt) old
  exact ⟨e,p⟩

theorem cursor (live : ∃ s, P.clu (P.cta s) = P.clu (P.cta t) ∧ c.runs s ≠ []) :
    ∃ i, c.Cursor t i := by
  rcases c.lane live with ⟨i,pause⟩|⟨finished,done⟩
  · exact ⟨i,c.at_wait pause⟩
  refine ⟨_,le_rfl,?_,.inr ⟨rfl,finished⟩⟩
  intro j k l v _ old
  obtain ⟨b,hb⟩ := c.total (.own t j k l) (by simp [Prog.evAt,old])
  have ev := Prog.ev_own c.index.atName hb old
  exact ⟨⟨b,done b (by rw [Exec.thOf,ev])⟩,hb⟩

/-- Force a specified stopped lane to remain the witness when choosing
the boundaries of its peers. -/
theorem choose {A : Type} {a : A} (lane : A → Th)
    (group : ∀ x, P.clu (P.cta (lane x)) = P.clu (P.cta (lane a)))
    (p : c.Waiting (lane a) i) :
    ∃ stop : A → Nat, (∀ x, c.Cursor (lane x) (stop x)) ∧ ∃ x, c.Waiting (lane x) (stop x) := by
  classical
  have alive : c.runs (lane a) ≠ [] := by
    intro none
    have := c.record p
    simp [none] at this
  choose f ok using fun x => c.cursor (t := lane x) ⟨lane a,(group x).symm,alive⟩
  refine ⟨Function.update f a i,?_,a,by simpa using p⟩
  intro x
  by_cases eq : x = a
  · subst x
    simpa using c.at_wait p
  simpa [Function.update_of_ne eq] using ok x

end Lachesis.Project.Stall
