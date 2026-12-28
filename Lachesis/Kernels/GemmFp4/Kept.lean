import Kernels.GemmFp4.Barrier

/-! # Two facts that hold before every call

Register 165 can only hold a policy the launch accepts. The cluster barrier has three
rounds in the prologue. Branches never cross one of its arrivals or waits. -/
namespace Lachesis.GemmFp4
open Front Static Warp
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc} {env : Env Reg Loc}
  {i : Instr Reg} {g : Guard Reg} {d : KDecoded}

/-- Count both halves of a round. -/
def countAt (p : Nat) : Nat :=
  if p ≤ 93 then 0 else if p = 94 then 1 else if p ≤ 111 then 2 else if p = 112 then 3
  else if p ≤ 121 then 4 else if p ≤ 146 then 5 else 6

private def inc : Instr Reg → Nat
  | .cluArrive .. | .cluWait => 1
  | _ => 0

private def early : Instr Reg → Bool
  | .cluArrive .. | .cluWait | .ld .. | .prefetchMap .. | .alu .. | .bra .. | .mbInit ..
  | .shfl .. | .fence .. | .elect .. | .mapa .. | .unpack .. => true
  | _ => false

private def jump (p : Nat) : Instr Reg → Bool
  | .bra t => countAt p == countAt t
  | .brx .. => false
  | _ => true

private def makes : Instr Reg → Bool | .createPolicy 165 _ => true | _ => false

private def check (p : Nat) (g : Guard Reg) (i : Instr Reg) : Bool :=
  (makes i || !(Instr.dsts i).contains 165) &&
  (p > 146 || early i) && (inc i == 0 || g.isNone) && jump p i &&
  countAt (p+1) == countAt p + inc i

private theorem checked :
    text.program.body.zipIdx.all (fun ((g,i),p) => check p g i) = true := by by_reduction

private theorem hint (site : env.code[s.pc]? = some (g,i)) (valid : Valid env s r z)
    (line : makes i || !(Instr.dsts i).contains 165)
    (old : env.policy (data s 165 % 2^64)) : env.policy (data z 165 % 2^64) := by
  obtain ⟨g',i',eq,facts⟩ := stepFacts valid
  cases eq.symm.trans site
  simp only [Bool.or_eq_true,Bool.not_eq_true'] at line
  rcases line with yes|no
  · unfold makes at yes; split at yes <;> try contradiction
    rw [Valid,site] at valid
    rcases post_of_step valid with ⟨_,_,pick,h⟩|⟨_,_,rfl⟩
    · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨_,_,_,_,_,ok,_,rfl⟩ := h
      simp only [data,TState.adv,TState.set,ite_true,Option.getD_some,Nat.mod_mod]
      exact (Option.guard_eq_some' _).mp ok
    · exact old
  · unfold data
    rw [facts.regs _ (by simpa using no)]
    exact old

private theorem fold_clu {α : Type} (f v : α → Nat) (xs : List α) (u : State) :
    (xs.foldl (fun t a => t.set (f a) (v a)) u).clu = u.clu := by
  induction xs generalizing u with
  | nil => rfl
  | cons a xs ih => rw [List.foldl_cons,ih]; rfl

private theorem meet_clu {v : Nat} {told : Told} {pick : Pick} {ord ok : Bool}
    {rest : List (List (Ev Loc))} {u : Option State}
    (h : meetStep env s i v ord told pick rest u ok = some (r,z)) (good : r.fails = false)
    (keeps : ∀ a, u = some a → a.clu = s.clu + inc i) : z.clu = s.clu + inc i := by
  obtain ⟨_,eq,ez⟩ := meetStep_read h
  rw [← eq] at good
  revert good ez
  cases e : MeetOk s told.ins && ok <;> cases u <;> intro good ez <;> simp at good
  rename_i a; rw [← ez]; exact keeps a rfl

private theorem increments (form : early i) (run : Took env s i r z) (good : r.fails = false) :
    z.clu = s.clu + inc i := by
  obtain ⟨told,pick,h⟩ := run
  cases i <;> try contradiction
  all_goals
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    cases_type* And Exists
    try subst_vars
    first
      | rfl
      | exact fold_clu _ _ _ _
      | refine meet_clu ‹_› good ?_
  all_goals
    intro a ha
    simp only [Option.map_eq_some_iff,Option.some.injEq] at ha
    try cases_type* And Exists
    subst_vars
    rfl

private theorem next_count (end' : 146 < env.code.length)
    (b : jump s.pc i) (advance : countAt (s.pc+1) = countAt s.pc + inc i)
    (n : nextPc env s g i = some z.pc) (small : z.pc ≤ 146) :
    s.pc ≤ 146 ∧ countAt z.pc = countAt s.pc + inc i := by
  have shift : z.pc = s.pc + 1 ∨ (∃ t, i = .bra t ∧ t = z.pc) := by
    unfold nextPc at n
    split at n <;> try contradiction
    · exact .inr ⟨_,rfl,Option.some.inj n⟩
    · have := Option.some.inj n; omega
    · exact .inl (Option.some.inj n).symm
  rcases shift with eq|⟨_,rfl,rfl⟩
  · rw [eq] at small ⊢
    exact ⟨by omega,advance⟩
  · simp only [jump,beq_iff_eq] at b
    exact ⟨by unfold countAt at b; split_ifs at b <;> omega,b.symm⟩

private theorem retain (site : env.code = text.program.body) (valid : Valid env s r z)
    (good : r.fails = false)
    (old : env.policy (data s 165 % 2^64) ∧ (s.pc ≤ 146 → s.clu = countAt s.pc)) :
    env.policy (data z 165 % 2^64) ∧ (z.pc ≤ 146 → z.clu = countAt z.pc) := by
  obtain ⟨g,i,line,facts⟩ := stepFacts valid
  have h := List.all_eq_true.mp checked ((g,i),s.pc)
    (List.mk_mem_zipIdx_iff_getElem?.mpr (site ▸ line))
  simp only [check,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨pol,pre⟩,guarded⟩,j⟩,edge⟩ := h
  refine ⟨hint line valid pol old.1,fun low => ?_⟩
  obtain ⟨small,count⟩ := next_count (env := env) (by rw [site]; decide +kernel) j edge (facts.pc good) low
  rw [count,← old.2 small]
  rw [Valid,line] at valid
  rcases post_of_step valid with ⟨_,took⟩|⟨skip,_,rfl⟩
  · exact increments (by simpa [Nat.not_lt.mpr small] using pre) took good
  · simp only [Bool.or_eq_true,beq_iff_eq] at guarded
    rcases guarded with zero | none'
    · rw [zero]; rfl
    · cases Option.isNone_iff_eq_none.mp none'
      cases skip

/-- The cache hint and the round number up to any call on a checked prefix. -/
theorem kept {n : Nat} {win : Bool} {rs : List (StepOut Loc)}
    {x : Flow.Tape ((ℓ.prog text.program).env t) rs}
    (le : n ≤ (tape t win).length)
    (past : ∀ m < n, ∀ a, (tape t win)[m]? = some a → a.Good x m) :
    ((ℓ.prog text.program).env t).policy (data (x.st n) 165 % 2^64) ∧
    ((x.st n).pc ≤ 146 → (x.st n).clu = countAt (x.st n).pc) := by
  induction n with
  | zero => rw [x.start]; exact ⟨rfl,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨_,_,v,ok,_⟩ := past n (by omega) _ (List.getElem?_eq_getElem le)
    exact retain rfl v ok (ih (by omega) fun m lt => past m (by omega))

private theorem phase_lines {role : Role} (ok : role.Ok) :
    (role.legs.logs.all fun l => l.log.all fun a =>
      match a.op with
      | some (.cluArrive _) => decide (a.pc ≤ 146 ∧ countAt a.pc % 2 = 0)
      | some .cluWait => decide (a.pc ≤ 146 ∧ countAt a.pc % 2 = 1)
      | _ => true) = true := by by_roles ok


theorem phase {c : Slot} {win : Bool} {j : Instr Flow.Term} (mem : c ∈ tape t win)
    (op : c.op = some j) (pc : s.pc = c.spot.pc)
    (round : s.pc ≤ 146 → s.clu = countAt s.pc) :
    match j with
    | .cluArrive _ => s.clu % 2 = 0
    | .cluWait => s.clu % 2 = 1
    | _ => True := by
  obtain ⟨l,place,S,a,ha,_,_,_,rfl⟩ := tape_slot mem
  obtain ⟨eq,_,_,_,_,hl⟩ := S.one a.pc
  have entry := List.all_eq_true.mp
    (List.all_eq_true.mp (phase_lines (Contract.kind_role t win)) l hl) a ha
  change a.op = some j at op
  change s.pc = (place a.pc).pc at pc
  rw [eq] at pc
  rw [pc] at round
  rw [op] at entry
  cases j <;> try trivial
  all_goals
    simp only [decide_eq_true_eq] at entry
    rw [round entry.1]
    exact entry.2

private theorem hint_line {rank tid z i k p : Nat} {u : Src Reg}
    (line : call ℓ rank tid z i k (data s) p = .policy u) :
    u = .imm 0 ∨ u = .imm (data s 165) := by
  revert line
  by_lines intro h; cases h
  all_goals first | left; rfl | right; rfl

theorem policy_step {rank tid z i k p : Nat} {u : Src Reg}
    (line : call ℓ rank tid z i k (data s) p = .policy u)
    (ok : env.policy (data s 165 % 2^64)) (zero : env.policy 0) :
    (∃ r z, Took env s (.policy u) r z) ∧
    ∀ r z, Took env s (.policy u) r z → r.fails = false ∧ z.regs = s.regs := by
  obtain ⟨a,rfl,valid⟩ : ∃ a, u = .imm a ∧ env.policy (a % 2^64) := by
    rcases hint_line line with h|h
    · exact ⟨0,h,zero⟩
    · exact ⟨_,h,ok⟩
  constructor
  · apply can
    simp only [Instr.step,TState.val,guard,valid,ite_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.isSome_some]
  rintro r z ⟨told,pick,step⟩
  simp only [Instr.step,TState.val,Option.bind_eq_bind,Option.bind_some,valid,guard,ite_true,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨rfl,rfl⟩ := step
  exact ⟨rfl,rfl⟩

end Lachesis.GemmFp4
