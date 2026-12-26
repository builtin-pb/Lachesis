import Kernels.MegaMoeEightGpus.Main
import Kernels.MegaMoeEightGpus.Exist

/-! # The claim, from what every run shows -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec

/-- After an admitted execution a tile copy's step names a map of its launch: what the library asks (`runs_of_safe`), since which map a line names comes from a task. -/
def NamesMaps (S : Launches) (C : Calls) : Prop := ∀ runs, S.prog.Runs runs → ∀ (E : Type) (G : Exec (ids (Launches.Thread S) (Nat × Nat) (Nat × Nat) Loc S.host) E), S.prog.Executes runs G → G.Admitted →
  ∀ (κ : Fin S.launches.length), Setup ⟨S, κ⟩ C → ∀ (t : Thread ⟨S, κ⟩) (s z : TState Nat) (r : StepOut Loc),
  Lachesis.Run (MegaMoeEightGpus.env ⟨S, κ⟩ t) (MegaMoeEightGpus.env ⟨S, κ⟩ t).start (runs ⟨κ, t⟩) s → Valid (MegaMoeEightGpus.env ⟨S, κ⟩ t) s r z →
  ∀ g dw sw dst src sz mb cm two n, s.pc < 6503 → line s.pc = (g, .cpBulk dw sw dst src sz mb cm two) → (∀ k, sz ≠ .bytes k) →
  g.eval (MegaMoeEightGpus.env ⟨S, κ⟩ t) s = some true → s.val (MegaMoeEightGpus.env ⟨S, κ⟩ t) (if sw = .sp .global then src else dst) = some n →
  (S.launches[κ].ℓ.maps.lookup n).isSome

/-- **The claim, from what every run of an admitted program shows.** -/
theorem claim_of (R : ∀ {S C}, Hosts C S → Rest S C) (named : ∀ {S C}, Hosts C S → NamesMaps S C) : LaunchesClaim texts Hosted := by
  obtain ⟨ds, hd, w, d, rfl, ha⟩ := sample_admits
  have D := Decoded.of hd
  refine ⟨_, hd, ?_, ⟨_, ha, _, sample_contract w d⟩, fun S hS ⟨C, hC⟩ => ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [⟨D.writer.unfused, D.writer.guardedUni⟩, ⟨D.kernel.unfused, D.kernel.guardedUni⟩]
  · have h : Hosts C S := ⟨_, hC, hS, hd⟩
    have hs : S.prog.Safe := safe h (R h)
    exact ⟨hs, runs_of_safe hd hS hC (named h) hs⟩

end Lachesis.MegaMoeEightGpus
