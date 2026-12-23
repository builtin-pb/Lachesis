import Proofs.Snapshot.Fp8Gemm.Grant.Only
import Proofs.Snapshot.Fp8Gemm.Grant.Record

/-! # Only an allocation uses the pair's hand-over byte -/
namespace Lachesis.Project.Tensor
open Front Warp Flow

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads} {s z : State} {r : StepOut Loc} {i : Instr Nat}

theorem handed {u : Nat} {w : Bool} (hit : Touch r (.hand u) w) (run : Took ((ℓ.prog d).env t) s i r z) :
    (reach i).all (·.hand) = true := by
  cases known : reach i with | none => rfl | some x =>
  rcases hit.named known run with (⟨_,_,_,_,loc⟩|⟨_,_,he⟩|⟨_,_,he⟩|⟨_,he⟩|⟨_,p,pair,⟨yes,_⟩|⟨a,he⟩⟩)|⟨_,he⟩
  · exact absurd (located (ℓ := ℓ) (d := d) (t := t) loc) (by simp [windowLoc])
  · cases he
  · cases he
  · cases he
  · exact yes
  · change (if d.paired then some (pairOf ℓ.clusters t.1) else none) = some p at pair
    split at pair <;> cases pair
    cases a <;> simp [pairOf] at he
  cases he

end Lachesis.Project.Tensor
