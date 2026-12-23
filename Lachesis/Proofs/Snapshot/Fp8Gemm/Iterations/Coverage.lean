import Proofs.Snapshot.Fp8Gemm.Iterations.Load
import Proofs.Snapshot.Fp8Gemm.Iterations.Mma
import Proofs.Snapshot.Fp8Gemm.Halt.Entry

/-! # Both uses of a covered input -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ}
  {x : Actor} {i j : Nat}

variable {h : Host ℓ program a b c} (v : View h runs G)

theorem covered (all : Total (ℓ.prog program) runs v.name) (t : Thread ℓ) : Present v t := by
  intro j ev he
  exact all _ (by rw [Prog.evAt,he]; rfl)

section
variable {h : Host ℓ program a b c} {C : Stall (ℓ.prog program)}
  {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 2400000 in
theorem first : straight program.body 0 2 := by by_reduction

include f in
theorem prior (x : Actor) : Present v (place h u x) := by
  let t := place h u x
  have lt : 2 < f.stop x := by
    by_contra! early
    obtain ⟨j,le,pc⟩ := f.published x
    have live := le.trans (f.cursor x).bound
    have site := (v.run t).sequential (v.start t) (i:=0)
      (fun _ => by rw [v.start]; rfl) first (le.trans early) (by simpa using live)
    rw [f.actual] at site
    simp only [Nat.zero_add] at site
    change ((C.tape (place h u x)).st j).pc = j at site
    omega
  intro j ev he
  rw [f.aligned]
  exact (f.cursor x).earlier lt he
end

end Lachesis.Gemm.Iterations
