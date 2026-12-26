import Kernels.MegaMoeEightGpus.Give

/-! # A line that has its step and meets nobody does not fail -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {L : Type} {e : Env Nat L} {s s' : TState Nat} {r : StepOut L} {told : Told} {pick : Pick}

/-- The lines that meet nobody and copy nothing. -/
def aloneI : Instr Nat → Bool
  | .ld .. | .st .. | .alu .. | .approx .. | .unpack .. | .bra .. | .fence .. | .atom .. | .red .. | .stAsync .. | .mbInit .. | .arrive .. | .waitLoop .. | .spin .. | .mapa .. | .groupCommit .. | .asyncWait .. | .mma .. | .tcCp .. | .commit .. | .prefetchMap .. | .policy .. | .exit => true
  | _ => false

theorem no_fail {r : StepOut L} (h : ∀ st ∈ r.own, Ev.fail ∉ st) : r.fails = false := by
  cases hf : r.fails with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨st, h1, h2⟩ := StepOut.fails_iff.1 hf
    exact h st h1 h2

theorem alone_quiet {i : Instr Nat} (hi : aloneI i = true) (h : i.step e s told pick = some (r, s')) : r.fails = false := by
  refine no_fail ?_
  cases i
  all_goals first | (exfalso; cases hi; done) | skip
  all_goals simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h <;> (try casesm* _ ∧ _, ∃ _, _) <;> subst_vars
  all_goals
    intro st hst hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    try (rcases hst with rfl | rfl)
    all_goals try subst hst
    all_goals try (simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hf; done)
    all_goals try (obtain ⟨_, _, hf⟩ := List.mem_map.1 hf; cases hf; done)

theorem bulk_quiet {dw sw : Win} {dst src : Src Nat} {sz : Span Nat} {mb : Option (Src Nat)} (h : (Instr.cpBulk dw sw dst src sz mb none false).step e s told pick = some (r, s'))
    (hm : (∃ n, sz = .bytes n) ∨ (e.tmap (s.num e (if sw = .sp .global then src else dst))).isSome) : r.fails = false := by
  obtain ⟨b, ps, ls, ld, lf, sg, -, -, -, -, -, -, -, -, rfl, -⟩ := bulk_one h hm
  exact no_fail fun st hst hf => by
    rw [List.mem_singleton] at hst; subst hst
    rw [List.mem_singleton] at hf; cases hf
end Lachesis.MegaMoeEightGpus
