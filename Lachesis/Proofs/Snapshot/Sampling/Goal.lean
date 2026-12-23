import Proofs.Snapshot.Sampling.Rounds

/-! # The kernel's claim -/
namespace Lachesis.Samp
open Front
open Targets.FiTopkToppSampling hiding text

/-- **FlashInfer's top-k and top-p sampling is safe** on every launch its host makes. -/
theorem kernel : KernelClaim Targets.FiTopkToppSampling.text Contract :=
  claim fun _ => won

/-- **And it samples**: every complete execution writes, for each output, the token `Output` says is drawn. -/
theorem samples : ∀ ℓ d, decodeKernelText Targets.FiTopkToppSampling.text = .ok d → Contract ℓ d → ∀ runs, (ℓ.prog d).Runs runs → (ℓ.prog d).Complete runs →
    ∀ (E : Type) (X : Exec _ E), (ℓ.prog d).Executes runs X → X.Admitted → Output ℓ d X := by
  intro ℓ d hd hc runs hr complete E X hx ha
  obtain rfl := Except.ok.inj (hd.symm.trans decoded)
  obtain ⟨h1, h2, h3⟩ := output (won hc) hc hr complete hx ha
  refine ⟨h1, fun small b hb => ?_, h3⟩
  obtain ⟨c, rfl, s, does, w⟩ := h2 small b hb
  exact ⟨s, does.sampled (known_of hc c) small, w⟩

end Lachesis.Samp
