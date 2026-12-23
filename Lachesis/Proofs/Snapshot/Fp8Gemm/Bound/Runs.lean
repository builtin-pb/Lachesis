import Proofs.Snapshot.Fp8Gemm.Bound.Outer
import Proofs.Snapshot.Shared.Project.Extent

/-! # Uniform boundedness for all admitted GEMM executions -/
namespace Lachesis.Gemm.Bound
open Front Project Flow Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ}
  {y : Actor}

/-- Two adjacent loader loops and one multiplier loop. -/
def loops : List WordLoop :=
  [⟨439,484,486,489,370,405,.imm 1⟩,
   ⟨495,539,540,542,367,442,.reg 407⟩,
   ⟨895,903,998,1002,719,842,.reg 749⟩]

set_option maxRecDepth 65000
set_option maxHeartbeats 12000000 in
theorem counters : ∀ p ∈ loops, p.Checked program.body := by
  simp only [loops,List.mem_cons,List.not_mem_nil,or_false]
  rintro p (rfl|rfl|rfl)
  all_goals
    refine ⟨by decide,rfl,rfl,rfl,?_,?_⟩ <;> by_reduction

set_option maxHeartbeats 8000000 in
theorem edges : WordLoop.check loops outer program.body := by by_reduction

noncomputable def budget (ℓ : KLaunch) := WordLoop.span loops program.body.length * (ℓ.nctas+2)

theorem bounded (h : Host ℓ program a b c)
    (hr : (ℓ.prog program).Runs runs) (events : (ℓ.prog program).Executes runs G)
    (ad : G.Admitted) (t : Thread ℓ) : (runs t).length ≤ budget ℓ := by
  choose z run using hr.1
  choose tape _ using fun y => Flow.of_run (run y)
  obtain ⟨name,index,cov⟩ := Index.full events
  obtain ⟨v,rfl,eq⟩ := View.actual h index cov.units ad hr tape
  exact WordLoop.extent (tape t) rfl counters edges (turns v cov hr.2.2 _ (eq t) le_rfl)

end Lachesis.Gemm.Bound
