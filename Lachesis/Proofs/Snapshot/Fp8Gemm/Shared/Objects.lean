import Proofs.Snapshot.Fp8Gemm.Claim
import Proofs.Snapshot.Fp8Gemm.Shared.Words

/-! # The machine's own words are settled

Every meeting word, named barrier, cluster round, allocator and warpgroup count, and every pair's hand-over byte. Nothing
here is about this kernel: its conflicting accesses there are atomic with each other in any program (`Words.settled`). -/
namespace Lachesis.Gemm.Shared
open Front Project

/-- `Sound.settled` at the machine's words and the hand-over bytes. -/
theorem settled_words {ℓ : KLaunch} {a b c : Nat} (h : Host ℓ program a b c) {runs : Thread ℓ → List (StepOut Loc)}
    (hr : (ℓ.prog program).Runs runs) {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    (hx : (ℓ.prog program).Executes runs G) (ad : G.Admitted) (l : Loc)
    (at_ : G.space l = .res ∨ ∃ u, l = .hand u) : Settled G l := by
  have ⟨_,_,_,_,_,_,_,space,_⟩ := hx
  rw [space] at at_
  have far : Warp.windowLoc l = false := by
    rcases at_ with at_|⟨_,rfl⟩
    · change program.V.spaceOf l = _ at at_
      rcases l with ⟨_,_|⟨_,_|_⟩,_⟩|_|_|_|_|_|_|_|_ <;> first | rfl | (simp only [Vars.spaceOf] at at_; split at at_ <;> contradiction) | contradiction
    rfl
  have ⟨race,fed⟩ := Words.settled hr hx h.admits.tiles ad far
  exact ⟨race,fed⟩

end Lachesis.Gemm.Shared
