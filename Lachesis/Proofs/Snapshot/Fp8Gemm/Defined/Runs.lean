import Proofs.Snapshot.Shared.Project.Law

/-! # A run and the effects issued past it, as one trace -/
namespace Lachesis.Project.Defined
open Flow

variable {L : Type} {e : Env Nat L} {s u z : State} {rs tail : List (StepOut L)}

theorem issuedRun (h : Run e s rs u) : RunBy (Issued e) s rs u := by
  induction rs generalizing s with
  | nil => exact h
  | cons r rs ih => obtain ⟨z,v,h⟩ := h; exact ⟨z,.inl v,ih h⟩

/-- A run and what follows it, as one trace that passes the state between them. -/
theorem through (h : RunBy (Issued e) s rs u) (more : RunBy (Issued e) u tail z) :
    RunBy (Issued e) s (rs++tail) z ∧ ∃ x : Trace e (rs++tail), x.st 0 = s ∧ x.st rs.length = u := by
  induction rs generalizing s with
  | nil => cases h; exact ⟨more,(trace_of_run more).imp fun x p => ⟨p.1,p.1⟩⟩
  | cons r rs ih =>
    obtain ⟨w,step,h⟩ := h
    obtain ⟨run,x,at_,mid⟩ := ih h
    refine ⟨⟨w,step,run⟩,⟨fun | 0 => s | i+1 => x.st i,?_⟩,rfl,mid⟩
    rintro (_|i) y hy
    · cases Option.some.inj hy
      change Issued e s r (x.st 0)
      rwa [at_]
    exact x.step (i := i) hy

end Lachesis.Project.Defined
