import Kernels.GemmFp4.WarpWait

/-! # Only a cluster or CTA barrier, an allocator operation or a phase wait can be first -/
namespace Lachesis.GemmFp4.Stall
open Front Static Warp
open Flow (State Took)
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

variable {env : Env Reg Loc} {s z : State} {r : StepOut Loc} {i : Instr Reg}

/-- A blocking operation or a read of an object without an update. -/
def examines (x : Op Empty .thread) : Bool := x.blocks || (x.obj && !x.writes)

private def localStep : Instr Reg → Bool
  | .ld .. | .st .. | .alu .. | .bra .. | .exit | .mapa .. | .policy .. | .prefetchMap .. | .createPolicy ..
  | .groupCommit .. | .asyncWait .. | .mbInit .. | .arrive .. | .fence .. | .cpBulk .. | .mma .. | .tcCp ..
  | .commit .. | .unpack .. => true
  | _ => false

private theorem nonblocking (hi : localStep i) (run : Took env s i r z)
    {k j : Nat} {b : Access Loc Empty .thread}
    (at_ : (r.own[k]?).bind (·[j]?) = some (.acc b)) (bl : examines b.op) : False := by
  obtain ⟨st,hst,hb⟩ := Option.bind_eq_some_iff.mp at_
  have stage := List.mem_of_getElem? hst
  have hit := List.mem_of_getElem? hb
  clear at_ hst hb
  obtain ⟨told,pick,run⟩ := run
  cases i <;> try contradiction
  case cpBulk =>
    obtain ⟨⟨rest,eq,hr⟩,_⟩ := cpBulk_own run
    rw [eq] at stage
    rcases List.mem_cons.mp stage with rfl|later
    · simp at hit
    rw [hr _ later] at hit
    simp at hit
  all_goals
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at run
    cases_type* And Exists
  all_goals subst_vars
  all_goals simp only [List.mem_singleton,List.not_mem_nil] at stage
  all_goals subst st
  all_goals simp [List.mem_map] at hit
  all_goals try cases_type* And Exists
  all_goals subst_vars
  all_goals cases bl

private def warpStep : Instr Reg → Bool
  | .elect .. | .shfl .. | .tcLd .. | .cluArrive .. | .tcWait .. => true
  | _ => false

private def OnlyWarp (env : Env Reg Loc) (s : State) (r : StepOut Loc) : Prop :=
  ∀ (k j : Nat) (b : Access Loc Empty .thread), (r.own[k]?).bind (·[j]?) = some (.acc b) → examines b.op →
    ∃ sm v, b = ⟨[env.meet full s.meets],.read sm (.wait (.reached (env.peers full))) v⟩

private theorem warp_meeting {x : Nat} {ord ok : Bool} {told : Told} {pick : Pick}
    {ys : List (List (Ev Loc))} {so : Option State}
    (only : ∀ st ∈ ys, ∀ b : Access Loc Empty .thread, Ev.acc b ∈ st → examines b.op = false)
    (mask : i.mask = some (.imm full))
    (run : meetStep env s i x ord told pick ys so ok = some (r,z)) : OnlyWarp env s r := by
  intro k j b hit block
  obtain ⟨st,hst,hb⟩ := Option.bind_eq_some_iff.mp hit
  have stage := List.mem_of_getElem? hst
  have mem := List.mem_of_getElem? hb
  obtain ⟨_,eq,_⟩ := meetStep_read run
  rw [← eq,maskAt_full mask] at stage
  cases yes : (MeetOk s told.ins && ok) <;> rw [yes] at stage
  · simp [StepOut.fail,meetEv] at stage
    rcases stage with rfl|rfl <;> simp at mem
  cases so <;> simp [StepOut.fail,syncEvs,meetEv] at stage
  · rcases stage with rfl|rfl|later|rfl
    · simp at mem; subst b; cases block
    · simp at mem; subst b; exact ⟨_,_,rfl⟩
    · exact Bool.noConfusion (block.symm.trans (only st later b mem))
    · simp at mem
  rcases stage with rfl|rfl|later
  · simp at mem; subst b; cases block
  · simp at mem; subst b; exact ⟨_,_,rfl⟩
  exact Bool.noConfusion (block.symm.trans (only st later b mem))

private theorem warp_only (mask : i.mask = some (.imm full)) (yes : warpStep i)
    (run : Took env s i r z) : OnlyWarp env s r := by
  obtain ⟨told,pick,run⟩ := run
  cases i <;> try contradiction
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
    try cases_type* Exists And
  all_goals try
    refine warp_meeting ?_ mask ‹_›
    simp [examines,Op.blocks,Op.writes,Op.obj]
  rename_i step
  rcases tcIssue_cases step with ⟨_,rfl,_⟩|⟨_,rfl,_⟩
  all_goals
    rintro (_|_|_|k) (_|_|j) b hit block <;> simp [syncEvs,meetEv,maskAt_full mask] at hit
    all_goals subst b; first | exact ⟨_,_,rfl⟩ | cases block

def barLines : List Nat := [366,647,823,837,876]
def tensorLines : List Nat := [646,875,888]
def asks : List Nat := [226,227,325,334,343,352,361,448,457,608,640,728,885]

theorem reading_site {ℓ : KLaunch} {t : Thread ℓ} {k j : Nat} {y : Access Loc Empty .thread}
    (v : Valid ((ℓ.prog text.program).env t) s r z)
    (hit : (r.own[k]?).bind (·[j]?) = some (.acc y)) (bl : examines y.op) :
    (∃ g i, ((ℓ.prog text.program).env t).code[s.pc]? = some (g,i) ∧ g.eval ((ℓ.prog text.program).env t) s = some true ∧
      i.mask = some (.imm full) ∧ ∃ sem val, y = ⟨[((ℓ.prog text.program).env t).meet full s.meets],
        .read sem (.wait (.reached (((ℓ.prog text.program).env t).peers full))) val⟩) ∨
    s.pc ∈ [94,112,146] ∨ s.pc ∈ barLines ∨ s.pc ∈ tensorLines ∨ s.pc ∈ asks := by
  have check : Static.lines (fun p gi => localStep gi.2 || (warpStep gi.2 && gi.2.mask == some (.imm full)) ||
      ([94,112,146] ++ barLines ++ tensorLines ++ asks).contains p) 0 text.program.body = true := by by_reduction
  obtain ⟨g,i,line,_⟩ := stepFacts v
  rw [Valid,line] at v
  obtain ⟨on,took⟩ := (post_of_step v).resolve_right (by rintro ⟨_,rfl,_⟩; simp at hit)
  have which := Static.lines.get check line
  simp only [Nat.zero_add,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,List.mem_append] at which
  rcases which with (easy | ⟨warp,mask⟩) | rest
  · exact (nonblocking easy took hit bl).elim
  · exact .inl ⟨_,_,line,on,mask,warp_only mask warp took k j y hit bl⟩
  exact .inr (by simpa only [or_assoc] using rest)

theorem First.sites {ℓ : KLaunch} (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
    {C : Stall ℓ} {t : Thread ℓ} {c : Slot} {k : Nat} (first : C.First t c k) :
    c.spot.pc ∈ [94,112,146] ∨ c.spot.pc ∈ barLines ∨ c.spot.pc ∈ tensorLines ∨ c.spot.pc ∈ asks := by
  obtain ⟨b,j,y,w,ev,bl,r,s,z,_,hit,count,v,site,_⟩ := first.wait
  rcases reading_site v hit (by simp [examines,bl]) with ⟨g,i,line,on,mask,sem,val,rfl⟩|rest
  · obtain ⟨_,_,same,facts⟩ := stepFacts v
    cases Option.some.inj (same.symm.trans line)
    have valid := v
    have meets : c.meets = true := by
      have e := facts.meets
      rw [slot_meets site valid,on,mask] at e
      cases hc : c.meets <;> simp [hc] at e ⊢
    rw [count,peers (by rw [h.threads])] at ev
    exact (first.no_warp a h meets w ev).elim
  rw [show s.pc = c.spot.pc from site.1] at rest
  simpa only [or_assoc] using rest

end Lachesis.GemmFp4.Stall
#print axioms Lachesis.GemmFp4.Stall.First.sites
