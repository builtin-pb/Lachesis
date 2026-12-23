import Proofs.Snapshot.Fp4Gemm.Front
import Proofs.Snapshot.Fp4Gemm.Replies

/-! # The parameters' loads, on the tapes -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State)

variable {ℓ : KLaunch} {t : Thread ℓ} {win : Bool}

theorem tape_rho {c : Slot} (hc : c ∈ tape t win) : ∃ i k, c.ρ = rho ℓ (role t win).rank (role t win).w t.2.val (pair t) i k := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := tape_slot hc
  exact ⟨_,_,rfl⟩

/-- A parameter's load of the table is one of the prologue's. -/
theorem fetch_line {rank tid z i k p k' : Nat} {ds : List Nat} {a : Src Nat} {o : Strength Rd} {x : Nat → Nat}
    (h : call ℓ rank tid z i k x p = .ld o (.sp .param) k' ds a) :
    p ∈ fetches.map (·.1) ∧ call ℓ rank tid z i k x p = prologue ℓ rank tid z i p := by
  revert h
  by_lines intro h; cases h <;> exact ⟨by decide,rfl⟩

theorem fetches_all {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} (v : View ℓ runs G)
    (n : Reckoned) (h : Host ℓ) : Fetches v := by
  intro t win m c r w k ds a mem hi pc row run seen
  have table := Option.some.inj (hi.symm.trans ((tape_call n h mem).resolve_left (by rintro no; simp [Slot.call,no] at hi) _))
  obtain ⟨line,eq⟩ := fetch_line table.symm
  obtain ⟨i,k',ρ⟩ := tape_rho mem
  have here := table.trans eq
  have := v.param_reply h (win := win) (i := c.spot.i) (i' := i) (k := k') line row pc (here ▸ run) seen
  rw [← here,← ρ] at this
  exact this

end Lachesis.Fp4
