import Model.Prog

/-! # Ordinary failure and the zero-length continuation -/

namespace Lachesis

theorem Run.take {R L : Type} [DecidableEq R] {env : Env R L} {s z : TState R} {rs : List (StepOut L)}
    (h : Run env s rs z) (i : Nat) : ∃ u, Run env s (rs.take i) u := by
  induction i generalizing s rs with
  | zero => exact ⟨s,by rw [List.take_zero]; rfl⟩
  | succ i ih =>
    cases rs with
    | nil => exact ⟨z,h⟩
    | cons r rs =>
      obtain ⟨u,hv,hr⟩ := h
      obtain ⟨v,hg⟩ := ih hr
      exact ⟨v,u,hv,hg⟩

namespace Prog

section Later

variable {R L : Type} [DecidableEq R] {env : Env R L} {s u : TState R}

/-- A run passes no failed line: its steps are later effects' (`Later`), ending where it ends. -/
theorem _root_.Lachesis.Run.later {rs : List (StepOut L)} (h : Run env s rs u) :
    RunBy (fun a r b => Valid env a r b ∨ NoStep env a ∧ r = ⟨[], []⟩ ∧ Past env a b) s rs u := by
  induction rs generalizing s with
  | nil => exact h
  | cons r rs ih => obtain ⟨v, hv, hr⟩ := h; exact ⟨v, .inl hv, ih hr⟩

theorem later_prepend {xs ys : List (StepOut L)} (hr : Run env s xs u) (hy : Later env u ys) :
    Later env s (xs ++ ys) := by
  induction xs generalizing s with
  | nil => have he : u = s := hr; exact he ▸ hy
  | cons r xs ih =>
    obtain ⟨v,hv,hr⟩ := hr
    obtain ⟨z,hz⟩ := ih hr
    exact ⟨z,v,.inl hv,hz⟩

/-- **A thread's issued records** (`Undefined`): a run from its start, then later effects only past a failure. -/
theorem issued_later {pre rs tail : List (StepOut L)} (hr : Run env env.start pre s) (he : rs = pre ++ tail)
    (ht : tail = [] ∨ NoStep env s ∧ Later env s tail) : Later env env.start rs := by
  subst he
  rcases ht with rfl | ⟨-, hy⟩
  · exact ⟨s, by simpa using hr.later⟩
  · exact later_prepend hr hy

end Later

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] [DecidableEq R]

/-- The judgment on ordinary runs alone (the fault test before including later effects). -/
def OrdinaryFailure (P : Prog Th Cta Clu L R) : Prop :=
  ∃ rs, P.Runs rs ∧ P.Stuck rs ∧ ∃ (E : Type) (G : Exec (ids Th Cta Clu L) E), P.Executes rs G ∧ G.Admitted

theorem OrdinaryFailure.undefined {P : Prog Th Cta Clu L R} (h : P.OrdinaryFailure) : P.Undefined := by
  obtain ⟨rs,⟨hr,hm,hs⟩,hf,he⟩ := h
  exact ⟨rs,hf,rs,fun t => ⟨_,[],(hr t).choose_spec,(List.append_nil _).symm,.inl rfl⟩,hm,hs,he⟩

/-- **An undefined program's issued records** (`Undefined`): runs from the starts, one of them stuck, extended by later
effects (`Later`) to records that meet, are scheduled and have an admitted execution. -/
theorem Undefined.issued {P : Prog Th Cta Clu L R} (h : P.Undefined) :
    ∃ runs issued, (∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s) ∧
      (∀ t, Later (P.env t) (P.env t).start (issued t)) ∧ (∀ t, runs t <+: issued t) ∧ P.Stuck runs ∧
      P.Met issued ∧ P.Scheduled issued ∧
      ∃ (E : Type) (G : Exec (ids Th Cta Clu L) E), P.Executes issued G ∧ G.Admitted := by
  obtain ⟨runs, hst, issued, hb, hm, hs, he⟩ := h
  refine ⟨runs, issued, fun t => ?_, fun t => ?_, fun t => ?_, hst, hm, hs, he⟩ <;>
    obtain ⟨s, tail, g, heq, ht⟩ := hb t
  exacts [⟨s, g⟩, issued_later g heq ht, ⟨tail, heq.symm⟩]

/-- The threads' runs are their issued records with nothing past a failure. -/
theorem runs_later {P : Prog Th Cta Clu L R} {rs : Th → List (StepOut L)}
    (h : ∀ t, ∃ s, Run (P.env t) (P.env t).start (rs t) s) (t : Th) : Later (P.env t) (P.env t).start (rs t) :=
  let ⟨_, g⟩ := h t; ⟨_, g.later⟩

theorem Runs.later {P : Prog Th Cta Clu L R} {rs : Th → List (StepOut L)} (h : P.Runs rs) :
    ∀ t, Later (P.env t) (P.env t).start (rs t) :=
  runs_later h.1

end Prog

end Lachesis
