import Proofs.Snapshot.Fp4Gemm.Elements

/-! # What the multiplies give the elements -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol Exec
open Cells

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool}

/-- **Each turn's last multiply leaves the whole sum of its block's half**, as the elements need it. -/
theorem last_all {T : Tale v (fun t => (runs t).length) wins} (W : Whole T) : Elements.LastSums T :=
  fun ⟨hq,_,_,_,work⟩ => last_sums W hq work

end Lachesis.Fp4
