import Proofs.Snapshot.Fp8Gemm.Inputs.Account
import Proofs.Snapshot.Fp8Gemm.Fitness

/-! # Matching on the decoded GEMM, including the retained events in a hang -/
namespace Lachesis.Gemm.Inputs
open Front Project Flow Scheduler Reader Traffic Prologue Iterations

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ}

  {h : Host ℓ program a b c} {v : View h runs G} {win : Nat → Nat → Fin 32}
  {p : Fin 2} {s : Fin 8} {m : Nat} {e f q : E} {d : Input}

theorem stopped (h : Host ℓ program a b c) (hang : (ℓ.prog program).Hangs) :
    ∃ (C : Stall (ℓ.prog program)) (v : View h C.runs C.H) (u : Fin ℓ.nctas) (win : Nat → Nat → Fin 32),
      Nonempty (Halt v u) ∧ Workers v u win ∧ (ledger v u win).Matched C.H := by
  obtain ⟨C,v,u,⟨f⟩⟩ := Halt.locate h hang
  obtain ⟨win,team⟩ := Workers.stopped f
  exact ⟨C,v,u,win,⟨f⟩,team,matched team⟩

end Lachesis.Gemm.Inputs
