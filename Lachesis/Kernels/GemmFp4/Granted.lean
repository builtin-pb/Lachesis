import Kernels.GemmFp4.Take

/-! # Only the even CTA's leader makes the grant -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

theorem granted (h : Contract ℓ text.program) (zero : kind t = 0)
    (v : Took Eₜ s (callAt t grantAt (data s)) r z)
    {k j : Nat} {x : Access Loc Empty .thread}
    (hit : (r.own[k]?).bind (·[j]?) = some (.acc x))
    {u : Nat} (mem : Loc.alloc u 2 ∈ x.fp) :
    t.2.val = 0 ∧ rank t = 0 ∧ u = 2 * pair t ∧ k = 2 ∧ j = 0 ∧
      ∃ b w, x = ⟨[.alloc u 2],.rmw .weak (.alloc b 16) (some (.wait (.room 16))) w⟩ ∧
        ((Cond.room 16).eval w = some true → w.fits b 16) := by
  obtain ⟨told,key,b,cs,late,_,other,fit,eq⟩ := (take_record h zero v).2 (.inr ⟨_,_,_,hit⟩)
  have apart : ∀ u, Loc.alloc u 2 ∉ cs := by
    intro u mem
    obtain ⟨_,_,_,bad⟩ := other _ mem
    cases bad
  rw [eq] at hit
  by_cases lead : t.2.val = 0
  swap
  · rcases k with _|_|_|k <;> rcases j with _|_|j <;> simp [lead,syncEvs,meetEv] at hit
    all_goals subst x; simp [env_meet] at mem
  by_cases odd : rank t = 1
  · rcases k with _|_|_|_|_|_|_|k <;> rcases j with _|_|j <;> simp [lead,odd,syncEvs,meetEv] at hit
    all_goals subst x; simp [env_meet,bytes,Dynamic.bytes] at mem
  have even : rank t = 0 := by have := rank_lt t; omega
  cases late <;> rcases k with _|_|_|_|_|_|_|_|_|_|k <;> rcases j with _|_|j <;>
    simp [lead,odd,syncEvs,meetEv] at hit
  all_goals subst x; simp [env_meet,bytes,Dynamic.bytes,apart] at mem
  all_goals exact ⟨lead,even,mem,rfl,rfl,b,told.own 2,by rw [mem],fit lead even⟩

end Lachesis.GemmFp4
