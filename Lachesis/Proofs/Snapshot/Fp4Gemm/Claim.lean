import Proofs.Snapshot.Fp4Gemm.Sound
import Proofs.Snapshot.Fp4Gemm.ValidGauge
import Proofs.Snapshot.Fp4Gemm.Ring
import Proofs.Snapshot.Fp4Gemm.CellsSettled
import Proofs.Snapshot.Fp4Gemm.CellsTenure
import Proofs.Snapshot.Fp4Gemm.Objects
import Proofs.Snapshot.Fp4Gemm.OutputMemory
import Proofs.Snapshot.Fp4Gemm.EndsInside

/-! # The claim -/
namespace Lachesis.Fp4
open Front Static Project Warp

section
variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins}

/-- **No location races, and none is read before it is written.** -/
theorem settled (W : Whole T) (l : Loc) : Settled G l :=
  everywhere W (fun _ held => Cells.settled_tensor W _ held) (fun _ _ => ring_settled W) (fun _ _ lo hi => Stage.settled_stage W lo hi)
    (Stage.settled_heap W) l
end

/-- **FlashInfer's FP4 GEMM is safe and realizable at every launch its host makes.** -/
theorem claimed : KernelClaim text Contract := by
  refine claim fun {ℓ} h => ⟨fun {runs} hr {E G} hx ad l => ?_,fun {runs} hr {E G} hx ad => ?_,fun {runs} hr done {E G} hx ad => ends h hr done hx ad⟩
  · obtain ⟨v,wins,all,T⟩ := full_tale h hr hx ad
    exact settled ⟨all,matched T⟩ l
  · obtain ⟨v,wins,all,T⟩ := full_tale h hr hx ad
    exact Valid.valid all T (Cells.tenure ⟨all,matched T⟩)

end Lachesis.Fp4
