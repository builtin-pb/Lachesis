import Kernels.GemmFp4.Publication

/-! # Barrier storage is disjoint from the allocator, CTA barriers and cluster rounds -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2600000
variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc}
  {k j u o : Nat} {b : Access Loc Empty .thread}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

theorem away_take (h : Contract ℓ text.program) (zero : kind t = 0) (lo : o < 104)
    (run : Took Eₜ s (callAt t grantAt (data s)) r z) (hit : (r.own[k]?).bind (·[j]?) = some (.acc b))
    (mem : octet u o ∈ b.fp) : False := by
  obtain ⟨told,key,d,cs,late,_,cells,_,eq⟩ := (take_record h zero run).2 (.inr ⟨_,_,_,hit⟩)
  have miss : octet u o ∉ cs := by
    intro x
    obtain ⟨_,_,_,bad⟩ := cells _ x
    cases bad
  have word : octet u o ∉ bytes t.1 hand 4 := fun m => by
    have := (octet_mem.mp m).2.1
    unfold hand at this
    omega
  rw [eq] at hit
  obtain ⟨xs,outer,inner⟩ := Option.bind_eq_some_iff.mp hit
  have ho := List.mem_of_getElem? outer
  have hi := List.mem_of_getElem? inner
  simp only [List.mem_append,syncEvs,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with (rfl|rfl)|rest|rfl
  all_goals try (simp [meetEv] at hi; subst b; simp [env_meet] at mem)
  split_ifs at rest <;> simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at rest
  all_goals
    cases_type* Or
  all_goals subst xs; cases List.mem_singleton.mp hi
  all_goals simp [env_meet,word,miss] at mem

theorem away_leave (h : Contract ℓ text.program) (zero : kind t = 0) {pc : Nat} (line : pc = 872 ∨ pc = 881)
    (run : Took Eₜ s (callAt t (farewell t pc) (data s)) r z) (hit : (r.own[k]?).bind (·[j]?) = some (.acc b))
    (mem : octet u o ∈ b.fp) (no : b.op.writes = false) : False := by
  obtain ⟨told,key,x,y,blk,rest,_,safe,eq⟩ := (leave_record h zero line run).2 (.inr ⟨_,_,_,hit⟩)
  rw [eq] at hit
  by_cases lead : t.2.val = 0
  all_goals
    cases blk <;> rcases k with _|_|_|_|k <;> rcases j with _|_|j <;>
      simp [syncEvs,meetEv,lead] at hit
    all_goals first
      | (subst b; simp [env_meet] at mem)
      | exact Bool.noConfusion (no.symm.trans (safe b (List.mem_of_getElem? hit)).2.1)

theorem away_bar (h : Contract ℓ text.program) {id : BarId} {n : Nat}
    (valid : id = 2 ∧ n = 160 ∨ id = 1 ∧ n = 128) (v : Took Eₜ s (.bar (.imm id.val) (.imm n) .sync) r z)
    (hit : (r.own[k]?).bind (·[j]?) = some (.acc b)) (mem : octet u o ∈ b.fp) : False := by
  obtain ⟨told,⟨eq,unit⟩|⟨eq,_,unit⟩⟩ := barrier_form h valid v
  all_goals
    rcases k with _|_|_|_|k <;> rcases j with _|_|j <;>
      simp [eq,syncEvs,barEvs,meetEv,env_bar,env_meet] at hit
    all_goals subst b; simp at mem

theorem away_cluster (v : Took Eₜ s .cluWait r z)
    (hit : (r.own[k]?).bind (·[j]?) = some (.acc b)) (mem : octet u o ∈ b.fp) : False := by
  obtain ⟨told,pick,step⟩ := v
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
  obtain ⟨_,_,step⟩ := step
  rcases meetStep_cases step with ⟨_,rfl,_⟩|⟨_,rfl,_⟩
  all_goals
    rcases k with _|_|_|k <;> rcases j with _|_|j <;> simp [syncEvs,meetEv] at hit
    all_goals subst b; simp [env_meet,env_round] at mem

end Lachesis.GemmFp4
