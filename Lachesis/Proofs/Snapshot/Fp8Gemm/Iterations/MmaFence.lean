import Proofs.Snapshot.Fp8Gemm.Iterations.MmaLocation
import Proofs.Snapshot.Shared.Project.Fence

/-! # The commit is after a tensor-core fence in its thread -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ}
  {n i k : Nat}

open Prologue
namespace Mma

variable {h : Host ℓ program a b c} {v : View h runs G}
local notation "X" => v.run t
local notation "L" => List.length (runs t)

variable {win : Nat → Nat → Fin 32}

section
set_option maxRecDepth 64000
set_option maxHeartbeats 3500000
private theorem crossed : Interval.check ⟨902,997,[]⟩ program.body := by by_reduction
private theorem sync : program.body[901]? = some (none,.fence .tcAfter) := by by_reduction
end

theorem Worker.At.fence {w : Worker v win t} {e : E}
    (a : w.At 997 n k) (held : Project.Held G t k e) (live : k < L) :
    ∃ b i, i < k ∧ ((X).st i).pc = 901 ∧ v.name b = .own t i 0 0 ∧
      G.ev b = .own t (t,i) 0 (.fence .tcAfter) := by
  obtain ⟨i,lt,pc,_,_⟩ := Interval.source X crossed (by rw [v.start]; rfl)
    a.live (by rw [a.pc]; decide) a.pc.le
  have site := sync
  rw [←pc] at site
  have yes := Trace.atFence (v.start t) (lt.trans live).le site
  obtain ⟨b,pos,ev⟩ := v.index.fence held live lt yes.2
  exact ⟨b,i,lt,pc,pos,ev⟩

end Mma

end Lachesis.Gemm.Iterations
