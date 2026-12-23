import Proofs.Snapshot.Fp8Gemm.Defined.Multiply
import Proofs.Snapshot.Fp8Gemm.Iterations.Agreement

/-! # No meeting of the kernel fails

The lanes of a warp agree on every line they meet at and on the operand compared there, whatever the runs issue. -/
namespace Lachesis.Gemm.Defined
open Front Project Flow Reader Iterations

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {h : Host ℓ program a b c} (v : View h runs G)

/-- No meeting fails before the roles separate, nor at a loader's lines, nor where no other worker's lines have it fail. -/
theorem faultless (events : (ℓ.prog program).Executes runs G) (all : Total (ℓ.prog program) runs v.name) (t : Thread ℓ) {k : Nat}
    (live : k ≤ (runs t).length) (worker : ∀ d, d ≠ .loader → View.assigned t d → v.entry t ≤ k →
      (Job.work d).beginAt ≤ ((v.run t).st k).pc → ((v.run t).st k).pc ≤ (Job.work d).finish → ((v.run t).st k).pc ∈ meetings →
        ((v.run t).st k).fault = false) : ((v.run t).st k).fault = false := by
  by_contra bad
  simp only [Bool.not_eq_false] at bad
  rcases lt_or_ge ((v.run t).st k).pc 372 with low|past
  · cases k with
    | zero => rw [v.start] at bad; cases bad
    | succ k =>
      have same := (Trace.fault_line (x := v.run t) live bad).1
      exact Bool.noConfusion ((opening v events t live (same ▸ low)).symm.trans bad)
  have mem := failing v live past bad
  have away := (by decide : ∀ p ∈ meetings, (p ≤ 713 ∨ 810 ≤ p) ∧ p < 1853 ∧ p ≠ 372) _ mem
  rcases staged v live past with ready|gone|⟨entered,at_⟩
  · exact Bool.noConfusion ((Ready.clean ready).symm.trans bad)
  · have : program.body.length ≤ ((v.run t).st k).pc := List.getElem?_eq_none_iff.mp gone
    have size : 1853 < program.body.length := List.getElem?_eq_some_iff.mp Scheduler.exit_line |>.choose
    omega
  obtain ⟨lo,hi⟩ := at_.resolve_left (by omega)
  cases e : part t with
  | idle => rw [e] at lo; change 1853 ≤ _ at lo; omega
  | schedule => rw [e] at lo hi; change 718 ≤ _ at lo; change _ ≤ 807 at hi; omega
  | work d =>
    rw [e] at lo hi
    suffices free : ((v.run t).st k).fault = false by rw [free] at bad; cases bad
    by_cases load : d = .loader
    · subst load
      obtain ⟨win,elections⟩ := Warp.issued_winners v.issued v.met
      exact (Load.agreement v (win := win) elections e (fun y _ _ => covered v all y) live (by omega)).1
    exact worker d load e entered lo hi mem

theorem clean (events : (ℓ.prog program).Executes runs G) (all : Total (ℓ.prog program) runs v.name)
    (sch : (ℓ.prog program).Scheduled runs) (zero : Handle v) (t : Thread ℓ) {k : Nat} (live : k ≤ (runs t).length) :
    ((v.run t).st k).fault = false := by
  refine faultless v events all t live fun d load r entered lo hi mem => ?_
  cases d with
  | loader => exact (load rfl).elim
  | mma =>
    have : ((v.run t).st k).pc ≠ 372 := fun e => (by decide : 372 ∉ meetings) (e ▸ mem)
    change 810 ≤ _ at lo
    exact Mma.clean v zero all sch r live entered (by omega) hi
  | output => exact Output.clean v zero all sch r live entered lo

end Lachesis.Gemm.Defined
