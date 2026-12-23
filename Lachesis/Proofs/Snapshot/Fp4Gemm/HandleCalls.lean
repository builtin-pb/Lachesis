import Proofs.Snapshot.Fp4Gemm.LedgerTraffic

/-! # The calls up to the gate miss the word

A tape's calls up to its gate, and all of a loader's, write the word nowhere but at the allocation. -/
namespace Lachesis.Fp4
open Front Static Project Project.Defined Warp
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc} {u j : Nat}
local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-- **The calls up to a gate miss the word.** -/
theorem Host.call_aside (h : Host ℓ) {win : Bool} {p : Spot} {x : Nat → Nat} (made : Made t win p) (hp : p.pc < 379 ∨ p.pc = 644) (hj : j < 4)
    (run : Took Eₜ s (callAt t p x) r z) : ¬Touch r (word' u j) true := by
  have near {w : Word} (real : w.Real ℓ) : clear w.off 8 = true := by
    have := Word.bounds real; simp only [clear,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]; omega
  by_cases pay : p.pc ∈ payLines
  · have g := gives (x := x) h made pay
    generalize callAt t p x = i at g run
    cases g with
    | arrive real _ names => exact h.aside (a := .imm _) rfl rfl names (near real) hj run
    | commit all => obtain ⟨w,_,_,real,_,_,rfl,_⟩ := all 0 (by decide); exact h.aside (a := .imm (place _ w.off)) rfl rfl (.pair _ (rank_lt t)) (near real) hj run
    | load hi _ _ _ into placed box => exact h.inbound hi into placed box hj run
  · have g := leaves (t := t) (x := x) pay
    have plain : ∀ i, callAt t p x = i → (i matches .alloc .. | .st ..) = false := fun i => by
      unfold callAt; by_lines (rintro rfl; first | rfl | omega)
    have plain := plain _ rfl
    generalize callAt t p x = i at g run plain
    cases g with
    | idle quiet => exact h.mutes (Bool.and_eq_true_iff.mp quiet).1 run
    | keep | alloc => cases plain
    | wait => exact h.mutes rfl run
    | @init o _ seed =>
      have fits : o + 8 ≤ 104 ∧ o % 8 = 0 := (by decide : ∀ x ∈ seeds0 ++ seeds5, x.2.1 + 8 ≤ 104 ∧ x.2.1 % 8 = 0) _ seed
      exact h.aside rfl rfl .own (by simp [clear]; omega) hj run

end Lachesis.Fp4
