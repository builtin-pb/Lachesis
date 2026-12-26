import Kernels.GemmFp4.Phases

/-! # Which instructions can update a phase -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc} {env : Env Reg Loc} {i : Instr Reg}

def UpdateAt {R : Type} {p : Perf} (ls : List Loc) : Op R p → Prop
  | .rmw _ (.mb ..) .. | .rmw _ .mbInc .. => ∃ u o, o < 104 ∧ octet u o ∈ ls
  | _ => True

def Updates (r : StepOut Loc) : Prop :=
  (∀ st ∈ r.own, ∀ b : Access Loc Empty .thread, Ev.acc b ∈ st → UpdateAt b.fp b.op) ∧
  (∀ us ∈ r.unit, ∀ b ∈ us, UpdateAt b.fp b.op)

private def noneDue : Instr Reg → Bool
  | .ld .. | .st .. | .exit | .mapa .. | .policy .. | .prefetchMap .. | .createPolicy ..
  | .groupCommit .. | .asyncWait .. | .mbInit .. | .fence .. | .waitLoop .. | .mma .. | .tcCp ..
  | .cpBulk _ _ _ _ _ none .. | .bar _ _ .sync | .cluWait | .cluArrive .. | .elect .. | .shfl .. | .tcLd .. | .tcWait .. => true
  | _ => false

private theorem meet {key : Nat} {ord ok : Bool} {told : Told} {pick : Pick}
    {rest : List (List (Ev Loc))} {end_ : Option State}
    (away : ∀ st ∈ rest, ∀ b : Access Loc Empty .thread, Ev.acc b ∈ st → UpdateAt b.fp b.op)
    (run : meetStep env s i key ord told pick rest end_ ok = some (r,z)) : Updates r := by
  obtain ⟨_,eq,_⟩ := meetStep_read run
  rw [← eq]
  cases h : (MeetOk s told.ins && ok) <;> cases end_ <;>
    simp [Updates,syncEvs,StepOut.fail,meetEv,UpdateAt]
  · rintro st (hs|rfl)
    · exact away st hs
    simp
  exact away

private theorem uncharged (can : noneDue i) (v : Took env s i r z) : Updates r := by
  obtain ⟨told,pick,step⟩ := v
  cases i <;> try contradiction
  case cpBulk dw sw dst src sz mb cm g =>
    cases mb <;> try contradiction
    constructor
    · intro st hs b hb
      obtain ⟨⟨rest,form,quiet⟩,_⟩ := cpBulk_own step
      rw [form] at hs
      rcases List.mem_cons.mp hs with rfl|later
      · simp at hb
      rw [quiet _ later] at hb; simp at hb
    intro us hu b hb
    rcases bulk_access step hu hb with ⟨_,_,rfl,_⟩|⟨_,_,rfl,_⟩|⟨_,_,_,_,_,⟨_,_,_,_,bad,_⟩|⟨_,op⟩⟩
    · trivial
    · trivial
    · cases bad
    rcases op with op|⟨_,_,_,_,op,_⟩ <;> rw [op] <;> trivial
  case mma =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,_,_,_,_,us,units,rfl,_⟩ := step
    refine ⟨by simp,?_⟩
    intro u hu b hb
    obtain ⟨_,_,go⟩ := mapM_mem units u hu
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at go
    obtain ⟨_,_,_,_,_,_,rfl⟩ := go
    rcases List.mem_append.mp hb with p|p
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp p; trivial
    split at p
    · contradiction
    cases List.mem_singleton.mp p
    trivial
  case tcCp =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,_,_,_,_,_,_,us,units,rfl,_⟩ := step
    refine ⟨by simp,?_⟩
    intro u hu b hb
    obtain ⟨_,_,go⟩ := mapM_mem units u hu
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at go
    obtain ⟨_,_,_,_,_,_,rfl⟩ := go
    simp at hb; rcases hb with rfl|rfl <;> trivial
  case tcLd =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,run⟩ := step
    rcases tcIssue_cases run with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> simp [Updates,syncEvs,meetEv,UpdateAt]
  case bar b n f =>
    cases f <;> try contradiction
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at step
    obtain ⟨_,_,_,_,_,_,_,rfl,step⟩ := step
    refine meet ?_ step
    simp [barEvs,UpdateAt]
  all_goals
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    try cases_type* And Exists
  all_goals try
    refine meet ?_ ‹_›
    simp [UpdateAt]
  all_goals subst_vars
  all_goals simp [Updates,UpdateAt]

local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

private theorem at_word {u o : Nat} (bound : o + 8 ≤ 104) : ∃ v j, j < 104 ∧ octet v j ∈ bytes u o 8 :=
  ⟨u,o,by omega,octet_mem.mpr ⟨rfl,le_rfl,by omega⟩⟩

theorem Gives.updates {p : Spot} (h : Contract ℓ text.program) (g : Gives t p i)
    (run : Took Eₜ s i r z) : Updates r := by
  cases g with
  | arrive real due names pay told =>
    obtain ⟨_,rfl⟩ := arrival_record (h.mbar names real.off.1 real.off.2) told.2 run
    simp [Updates,UpdateAt]
    exact at_word (Word.bounds real).2
  | commit all =>
    obtain ⟨w,n,x,real,_,_,rfl,_⟩ := all 0 (by decide)
    obtain ⟨_,_,rfl⟩ := h.commit_record real.off.1 real.off.2 run
    simp [Updates,Access.signal,UpdateAt]
    exact ⟨at_word (Word.bounds real).2,at_word (Word.bounds real).2⟩
  | load hi big pay brings into placed box =>
    obtain ⟨ls,ld,lf,_,_,rfl,_,_⟩ := h.box_record hi into placed box run
    have := (Word.bounds (w := .full (pair t) _) (ℓ := ℓ) ⟨big,hi⟩).2
    cases lf.isEmpty <;> simp [Updates,Access.signal,UpdateAt] <;> exact at_word this

private theorem pool_edits {p : Spot} (h : Contract ℓ text.program) (zero : kind t = 0)
    (site : p = grantAt ∨ p = farewell t 872 ∨ p = farewell t 881)
    (run : Took Eₜ s (callAt t p (data s)) r z) (ok : r.fails = false) : Updates r := by
  rcases site with rfl|rfl|rfl
  · have record := take_record h zero run
    obtain ⟨_,_,_,_,late,_,_,_,eq⟩ := record.2 (.inl ok)
    simp only [Updates,record.1,eq]
    split_ifs <;> simp [syncEvs,meetEv,UpdateAt]
  · change Took Eₜ s .relinquish r z at run
    obtain ⟨told,pick,step⟩ := run
    simp only [Instr.step,h.pool,Option.bind_eq_bind,Option.bind_some] at step
    obtain ⟨ls,eq,⟨_,rfl,_⟩|⟨_,rfl,_⟩⟩ := tcStep_cases step
    swap; · simp [StepOut.fails] at ok
    split at eq <;> cases eq <;> simp [Updates,Env.peerWait,syncEvs,meetEv,UpdateAt]
  change Took Eₜ s (.dealloc (.imm 0) (.imm 512)) r z at run
  obtain ⟨told,pick,step⟩ := run
  simp only [Instr.step,h.pool,TState.val,show nUnits 512 = some 16 by rfl,Option.bind_eq_bind,Option.bind_some] at step
  obtain ⟨ls,eq,⟨_,rfl,_⟩|⟨_,rfl,_⟩⟩ := tcStep_cases step
  swap; · simp [StepOut.fails] at ok
  split at eq
  · obtain ⟨cs,_,done⟩ := Option.bind_eq_some_iff.mp eq
    cases done
    simp [Updates,Env.peerWait,syncEvs,meetEv,UpdateAt]
  cases eq
  simp [Updates,Env.peerWait,syncEvs,meetEv,UpdateAt]

theorem updates {p : Spot} (h : Contract ℓ text.program) (made : Made t (wins ℓ t) p)
    (run : Took Eₜ s (callAt t p (data s)) r z) (ok : r.fails = false) : Updates r := by
  by_cases pay : p.pc ∈ payLines
  · exact (gives h made pay).updates h run
  by_cases manage : p.pc ∈ Stall.tensorLines
  · obtain ⟨zero,site⟩ := (steps_iff manage).mp made
    exact pool_edits h zero site run ok
  refine uncharged ?_ run
  unfold callAt
  by_lines first | rfl | (rename_i e; first | exact (manage (by rw [e]; decide)).elim | exact (pay (by rw [e]; decide)).elim)

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.updates
