import Model.Prog

/-!
# What threads issue, and runs whose lines all have a step

The model judges what the threads issue (`Prog.Issued`), past lines that fail too. The search, the check and the proofs
also speak of runs, in which each line has a step (`Prog.Runs`), and of a program that an execution shows undefined
(`Prog.Undefined`).
-/

namespace Lachesis

/-- The record says that its line failed. -/
def StepOut.fails {L : Type} (r : StepOut L) : Bool := r.own.any (·.any (· matches .fail))

variable {R L : Type} [DecidableEq R] {env : Env R L}

theorem RunBy.append {next : TState R → StepOut L → TState R → Prop} {qs : List (StepOut L)} {z : TState R} :
    ∀ {rs : List (StepOut L)} {s u : TState R}, RunBy next s rs u → RunBy next u qs z → RunBy next s (rs ++ qs) z
  | [], _, _, rfl, g => g
  | _ :: _, _, _, ⟨v, hv, h⟩, g => ⟨v, hv, RunBy.append h g⟩

/-- What a thread issues, taken apart. -/
theorem RunBy.split {next : TState R → StepOut L → TState R → Prop} {qs : List (StepOut L)} {z : TState R} :
    ∀ {rs : List (StepOut L)} {s : TState R}, RunBy next s (rs ++ qs) z → ∃ u, RunBy next s rs u ∧ RunBy next u qs z
  | [], s, h => ⟨s, rfl, h⟩
  | _ :: _, _, ⟨v, hv, h⟩ => let ⟨u, h1, h2⟩ := RunBy.split h; ⟨u, ⟨v, hv, h1⟩, h2⟩

theorem Run.issues : ∀ {rs : List (StepOut L)} {s s' : TState R}, Run env s rs s' → Issues env s rs s'
  | [], _, _, h => h
  | _ :: _, _, _, ⟨u, h, k⟩ => ⟨u, .inl h, Run.issues k⟩

namespace Prog

variable {Th Cta Clu : Type} [Inhabited Cta] {host : HostProgram Clu L} (P : Prog Th Cta Clu L R host)

/-- **Runs of the threads** from their initial states, stopped anywhere, each line with a step (`Run`), meeting and scheduled as
`Issued` asks. -/
def Runs (runs : Th → List (StepOut L)) : Prop :=
  (∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s) ∧ P.Met runs ∧ P.Scheduled runs

/-- **The program is undefined**: an admitted execution of what its threads issue has a line that failed. -/
def Undefined : Prop :=
  ∃ runs, P.Issued runs ∧ ∃ (E : Type) (G : Exec (ids Th Cta Clu L host) E), P.Executes runs G ∧ G.Admitted ∧ G.Failed

variable {P}

theorem Runs.issued {runs : Th → List (StepOut L)} (h : P.Runs runs) : P.Issued runs :=
  ⟨fun t => (h.1 t).imp fun _ => Run.issues, h.2⟩

theorem Undefined.not_safe (h : P.Undefined) : ¬P.Safe := by
  obtain ⟨runs, hr, E, G, hx, ha, hf⟩ := h
  rintro ⟨⟨n, hn⟩, -⟩
  exact (hn runs hr E G hx ha).2.1 (.inr (.inr (.inr (.inr (.inr hf)))))

end Prog
end Lachesis
