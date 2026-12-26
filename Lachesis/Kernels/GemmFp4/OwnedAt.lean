import Kernels.GemmFp4.OwnedTensor
import Kernels.GemmFp4.OwnedCounter
import Kernels.GemmFp4.OwnedShared

/-! # Disjoint address ranges for the thread instructions -/
namespace Lachesis.GemmFp4
open Front Static Warp Flow
set_option maxRecDepth 3000
set_option maxHeartbeats 3600000
variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc} {p : Spot}

private theorem fresh {pc : Nat} (h : Contract ℓ text.program) {o n : Nat} (hi : o + 8 ≤ 104) (al : o % 8 = 0)
    (run : Took ((ℓ.prog text.program).env t) s (.mbInit (.imm (place (rank t) o)) (.imm n)) r z) : Owned pc t.1.val r :=
  init_owned hi (h.mbar .own (by omega) al) run

private theorem query {pc : Nat} (h : Contract ℓ text.program) {o : Nat} (hi : o + 8 ≤ 104) (al : o % 8 = 0)
    {q : Rd} {sc : Scope} {d b : Nat} (run : Took ((ℓ.prog text.program).env t) s (wait q sc d (place (rank t) o) b) r z) :
    Owned pc t.1.val r :=
  wait_owned hi (h.mbar .own (by omega) al) run

attribute [local irreducible] Flow.Took in
private theorem apart_calls (h : Contract ℓ text.program) {pc i k : Nat} {x : Nat → Nat}
    (pay : pc ∉ payLines) (manage : pc ∉ Stall.tensorLines)
    (run : Took ((ℓ.prog text.program).env t) s (call ℓ (rank t) t.2.val (pair t) i k x pc) r z) :
    Owned pc t.1.val r := by
  revert run
  by_lines
    intro run
    first
    | exact counters_owned rfl run
    | with_reducible first
      | exact outside_owned (param_outer (t := t)) (heap_param (t := t)) run
      | exact outside_owned (global_outer (t := t)) (fun _ => rfl) run
      | exact base_owned (t := t) h (by decide) run
      | exact fresh h (by decide) (by decide) run
      | exact query h (by decide) (by decide) run
      | exact query h (by unfold full'; omega) (by unfold full'; omega) run
      | exact query h (by unfold empty'; omega) (by unfold empty'; omega) run
    | exact (manage (by decide)).elim
    | exact (pay (by decide)).elim
    | exact keep_owned (t := t) h (by decide) (Nat.mod_lt k (by decide)) (by decide) (by decide) run

theorem outside_tensor (h : Contract ℓ text.program) (made : Made t (wins ℓ t) p)
    (run : Took ((ℓ.prog text.program).env t) s (callAt t p (data s)) r z)
    (manage : p.pc ∉ Stall.tensorLines) : Owned p.pc t.1.val r := by
  by_cases pay : p.pc ∈ payLines
  · exact (gives h made pay).owned h run
  exact apart_calls h pay manage run

theorem owned (h : Contract ℓ text.program) (made : Made t (wins ℓ t) p)
    (run : Took ((ℓ.prog text.program).env t) s (callAt t p (data s)) r z) (ok : r.fails = false) : Owned p.pc t.1.val r := by
  by_cases manage : p.pc ∈ Stall.tensorLines
  · obtain ⟨zero,rfl|rfl|rfl⟩ := (steps_iff manage).mp made
    · exact take_owned h zero run ok
    · exact leave_owned h zero (.inl rfl) run ok
    exact leave_owned h zero (.inr rfl) run ok
  exact outside_tensor h made run manage

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.owned
