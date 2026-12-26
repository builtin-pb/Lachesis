import Kernels.GemmFp4.Owned
/-! # Every direct access of the remaining instructions touches a counter -/
namespace Lachesis.GemmFp4
open Front Static Warp Flow
set_option maxRecDepth 5000
set_option maxHeartbeats 1650000

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc}
  {i : Instr Nat} {p : Spot} {pc : Nat}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

private theorem meet_owned {key : Nat} {ord ok : Bool} {told : Told} {pick : Pick}
    {rest : List (List (Ev Loc))} {end_ : Option State}
    (tail : ∀ st ∈ rest, ∀ b : Access Loc Empty .thread, Ev.acc b ∈ st → Own pc t.1.val b.fp b.op)
    (run : meetStep Eₜ s i key ord told pick rest end_ ok = some (r,z)) : Owned pc t.1.val r := by
  obtain ⟨_,eq,_⟩ := meetStep_read run
  rw [← eq]
  cases h : (MeetOk s told.ins && ok) <;> cases end_ <;>
    simp [Owned,syncEvs,StepOut.fail,meetEv,env_meet]
  · refine ⟨.sync trivial,.sync trivial,?_⟩
    rintro st (hs|rfl)
    · exact tail st hs
    simp
  exact ⟨.sync trivial,.sync trivial,tail⟩

def counters : Instr Reg → Bool
  | .exit | .mapa .. | .policy .. | .prefetchMap .. | .createPolicy ..
  | .groupCommit .. | .asyncWait .. | .fence .. | .mma .. | .tcCp .. | .cpBulk .. | .bar _ _ .sync
  | .cluWait | .cluArrive .. | .elect .. | .shfl .. | .tcWait .. | .tcLd .. => true
  | _ => false

theorem counters_owned (can : counters i) (v : Took Eₜ s i r z) : Owned pc t.1.val r := by
  obtain ⟨told,pick,step⟩ := v
  cases i <;> try contradiction
  case cpBulk =>
    obtain ⟨⟨rest,eq,hr⟩,_⟩ := cpBulk_own step
    intro st stage b hit
    rw [eq] at stage
    rcases List.mem_cons.mp stage with rfl|later
    · simp at hit
    rw [hr _ later] at hit
    simp at hit
  case tcLd =>
    obtain ⟨_,_,_,_,issue⟩ := tcLdStep_cases step
    rcases tcIssue_cases issue with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> simp [Owned,syncEvs,meetEv,env_meet]
    exact ⟨.sync trivial,.sync trivial⟩
  case bar b n f =>
    cases f <;> try contradiction
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at step
    obtain ⟨_,_,_,_,_,_,_,rfl,step⟩ := step
    refine meet_owned ?_ step
    simp [barEvs,env_bar]
    exact ⟨.sync trivial,.sync trivial⟩
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    try cases_type* And Exists
  all_goals try
    refine meet_owned ?_ ‹_›
    first | (simp [env_round]; done) | (simp [env_round]; exact .sync trivial)
  all_goals subst_vars
  all_goals simp [Owned]

theorem Gives.owned (h : Contract ℓ text.program) (g : Gives t p i)
    (run : Took Eₜ s i r z) : Owned pc t.1.val r := by
  cases g with
  | arrive real due names pay told =>
    obtain ⟨_,rfl⟩ := arrival_record (h.mbar names real.off.1 real.off.2) told.2 run
    simp [Owned]
    exact .word (Word.bounds real).2 (.inl rfl)
  | commit all =>
    obtain ⟨w,n,x,real,_,_,rfl,_⟩ := all 0 (by decide)
    obtain ⟨_,_,rfl⟩ := h.commit_record real.off.1 real.off.2 run
    simp [Owned]
  | load => exact counters_owned rfl run
end Lachesis.GemmFp4
