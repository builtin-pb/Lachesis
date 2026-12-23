import Proofs.Snapshot.Shared.Project.Stop
import Proofs.Snapshot.Shared.Project.Together

/-!
# Steps that wait at most for the current warp

A step carries either no blocking operation, or one warp rendezvous
with nonblocking side effects. An asynchronous issue before it counts
as a separate stage of the very same instruction.
-/
namespace Lachesis.Project
open Flow Warp

variable {e : Env Nat Loc} {s z : State} {out : StepOut Loc}
  {i : Instr Nat}

def warpOnly : Instr Nat → Bool
  | .alu .. | .bra .. | .exit | .ld .. | .st .. | .mapa .. | .mbInit .. | .fence .. | .arrive ..
  | .shfl .. | .elect .. | .barWarp .. | .prefetchMap .. | .cluArrive ..
  | .policy .. | .groupCommit .. | .asyncWait .. | .cpBulk .. | .tryCancel .. | .clcQuery ..
  | .mma .. | .commit .. | .tcLd .. | .tcWait .. | .unpack .. => true
  | _ => false

inductive Simple (e : Env Nat Loc) (s : State) (out : StepOut Loc) (op : Instr Nat) : Prop
  | silent : ¬Blocks out → Simple e s out op
  | meeting (pre post : List (List (Ev Loc))) (x ord mt) :
    op.mask.isSome → pre.length ≤ 1 → ¬Blocks ⟨pre,[]⟩ → ¬Blocks ⟨post,[]⟩ →
    out.own = pre ++ syncEvs e s x ord mt ++ post → Simple e s out op

namespace Simple

private theorem sync {x : Nat} {ord ok : Bool} {mt : Meet} {ys : List (List (Ev Loc))}
    {so : Option State} (clear : ¬Blocks ⟨ys,[]⟩)
    (h : meetStep e s i x ord mt ys so ok = some (out,z)) : Simple e s out i := by
  simp only [meetStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_,ms,_,_,_,_,h⟩ := h
  split at h <;> cases h
  · exact .meeting [] ys x ord mt (by rw [ms]; rfl) (by simp) (by simp [Blocks]) clear rfl
  exact .silent (by simp [Blocks,meetEv])

private theorem issue {x : Nat} {mt : Meet} {c : AsyncOp} {u : List (Access Loc Nat .unit)}
    {s0 : State} (h : tcIssue e s i x mt c u s0 = some (out,z)) : Simple e s out i := by
  simp only [tcIssue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨⟨r,s1⟩,hm,h⟩ := h
  cases h
  simp only [meetStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm
  obtain ⟨_,ms,_,_,_,_,hm⟩ := hm
  split at hm <;> cases hm
  · exact .meeting [[.issue c]] [] x false mt (by rw [ms]; rfl) (by simp) (by simp [Blocks]) (by simp [Blocks]) rfl
  exact .silent (by simp [Blocks,meetEv])

set_option maxHeartbeats 2500000 in
private theorem act {c : Choice i} (hi : warpOnly i)
    (h : Instr.step e s i c = some (out,z)) : Simple e s out i := by
  cases i <;> try contradiction
  case clcQuery _ _ _ fld =>
    rcases fld with _ | ⟨_,_⟩ <;> simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h <;> cases_type* Exists And <;>
      subst_vars <;> exact .silent (by simp [Blocks])
  all_goals
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    try cases_type* Exists And
    try subst_vars
  all_goals first
    | exact issue ‹_›
    | refine sync ?_ ‹_›
    | apply Simple.silent
  all_goals simp [Blocks,Op.blocks]

theorem valid {g} (site : e.code[s.pc]? = some (g,i)) (ok : warpOnly i)
    (step : Valid e s out z) : Simple e s out i := by
  rw [Valid,site] at step
  rcases post_of_step step with ⟨_,c,h⟩ | ⟨_,rfl,_⟩
  · exact act ok h
  exact .silent (by simp [Blocks])

end Simple
end Lachesis.Project
