import Proofs.Snapshot.Fp4Gemm.Track

/-! # Facts that a computation shows for every kind of thread

The kernel has sixteen roles, each with a fixed table of legs. `by_roles` evaluates a Boolean of a role's legs at all of them. -/
namespace Lachesis.Fp4
open Lean Elab Tactic

theorem Role.Ok.all {f : Role → Bool} {r : Role} (ok : r.Ok)
    (h : ([0,1].all fun rank => [0,1,4,5].all fun w => [true,false].all fun win => f ⟨rank,w,win⟩) = true) : f r = true :=
  Role.Ok.each (P := fun r => f r = true) (fun rank hr w hw win => List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h rank hr) w hw)
    win (by cases win <;> simp)) ok

/-- Close a concrete equation by kernel reduction, whatever its depth. -/
elab "by_computation" : tactic =>
  withTheReader Core.Context (fun c => { c with maxRecDepth := 100000 }) do evalTactic (← `(tactic| by_reduction))

/-- Close `f r = true` for a role `r` of the kernel by computing `f` at all of them. -/
macro "by_roles" ok:term : tactic => `(tactic| (apply Role.Ok.all $ok; by_computation))

end Lachesis.Fp4
