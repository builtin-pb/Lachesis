import Kernels.GemmFp4.Matrix
import Kernels.GemmFp4.Scalar

/-! # Discharging calls whose replies do not depend on a read -/
namespace Lachesis.GemmFp4
open Front Static
open Flow (Term Valuation State Took Can)
set_option maxHeartbeats 1000000
set_option maxRecDepth 50000

namespace Contract
variable {ℓ : KLaunch} {t : Thread ℓ} {s : State} (h : Contract ℓ text.program)
include h

theorem direct_can {z i k p : Nat} {x : Nat → Nat} (is : direct (call ℓ (rank t) t.2.val z i k x p)) :
    Can ((ℓ.prog text.program).env t) s (call ℓ (rank t) t.2.val z i k x p) := by
  have hr := rank_lt t
  have five (n : Nat) : n % 5 < 5 := Nat.mod_lt _ (by decide)
  revert is
  by_lines
    intro is
    first
      | contradiction
      | with_reducible first
        | (unfold factorA; exact h.factor (by decide) (lines.1 _ (five _) _ (by decide)))
        | (unfold factorB; exact h.factor (by decide) (lines.2 _ (five _) _ (by decide)))
        | exact h.multiply (five _) (by decide) (by decide) (by decide)
        | exact h.init_can (by decide) (by decide) rfl
        | exact h.init_can (by decide) (by decide) (by rcases (by omega : rank t = 0 ∨ rank t = 1) with e | e <;> simp [e,mbCount])
        | exact h.wait_can (by simp only [empty',full',accEmpty,accFull,paired]; omega) (by simp only [empty',full',accEmpty,accFull,paired]; omega)
        | exact h.wait_can (by decide) (by decide)
        | exact h.commit_can (by decide) (by decide)
        | exact h.arrive_can .own (by unfold full'; omega) (by unfold full'; omega)
        | exact h.arrive_can (.pair _ (by omega)) (by decide) (by decide)
        | exact h.arrive_can (.pair _ (by omega)) (by unfold full'; omega) (by unfold full'; omega)
        | exact h.commit_can (by simp only [empty']; omega) (by simp only [empty']; omega)
        | exact h.keep_can (by omega) (by decide) rfl
        | exact h.prefetch_can (by decide)
        | exact create_can
      | apply issued; rfl

end Contract

private theorem simple_reply {j : Instr Term} {ρ : Valuation} {s : State} {i : Instr Reg}
    (made_i : made j ρ s = some i) (is : direct i) (r : Role) (pc : Nat) : r.reply pc j = [] := by
  unfold made at made_i
  revert made_i
  fun_cases carry (Term.eval ρ) (shut ρ s) j <;> intro made_i <;> try rfl
  all_goals
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,reduceCtorEq] at made_i
  all_goals cases_type* And Exists
  all_goals subst_vars
  all_goals contradiction

private theorem simple_result {e : Env Reg Loc} {s z : State} {r : StepOut Loc} {i : Instr Reg}
    (is : direct i) (took : Took e s i r z) (ρ : Valuation) :
    r.fails = false ∧ Static.Results ρ s z i.dsts (replies i.dsts []) := by
  obtain ⟨told,pick,step⟩ := took
  revert is step
  fun_cases direct i <;> intro is step <;> try contradiction
  all_goals
    simp (config := { maxSteps := 300000 }) only [Instr.step,iter,runBody,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at step
    cases_type* Exists And
    subst_vars
    refine ⟨?_,fun b hold => ?_⟩
    · first | rfl | simp [StepOut.fails]
    · first | exact hold | exact hold.set (Flow.fits_unknown _ _) _

theorem direct_answer {ℓ : KLaunch} {t : Thread ℓ} {win : Bool} {n : Nat} {c : Slot}
    (h : Contract ℓ text.program) (a : ℓ.Admits text.program)
    {rs : List (StepOut Loc)} {x : Flow.Tape ((ℓ.prog text.program).env t) rs}
    (mem : c ∈ tape t win) (at_ : c.At ((ℓ.prog text.program).env t) (x.st n))
    (reply : c.reply = (c.op.map ((role t win).reply c.spot.pc)).getD [])
    (yes : direct (callAt t c.spot (data (x.st n)))) : Answer x n c := by
  intro i eq
  obtain ⟨j,hj,hm⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨table,took⟩ := call_facts h a mem at_ eq
  have can := h.direct_can (t := t) (s := x.st n) yes
  unfold callAt at table yes
  rw [table] at yes can
  obtain ⟨told,pick,r,z,step⟩ := can
  refine ⟨⟨r,z,told,pick,step⟩,fun r read => ?_⟩
  rw [reply,hj,Option.map_some,Option.getD_some,simple_reply hm yes]
  exact simple_result yes (took _ read) _

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.direct_answer
