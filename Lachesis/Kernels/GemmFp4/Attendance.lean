import Kernels.GemmFp4.Past
import Kernels.GemmFp4.Publish
import Proofs.Kit.Warp.Count

/-! # Identifying the 160 lanes of the allocation barrier -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 1600000

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc}
  {issued : Thread ℓ → List (StepOut Loc)} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {l : Loc} {wr : Bool} {c : Nat}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

/-- A read or write by the thread or by one of its units. -/
def Touch (r : StepOut Loc) (l : Loc) (wr : Bool) : Prop :=
  (∃ st ∈ r.own, ∃ b : Access Loc Empty .thread, .acc b ∈ st ∧ l ∈ b.fp ∧ b.op.writes = wr) ∨
    ∃ u ∈ r.unit, ∃ b ∈ u, l ∈ b.fp ∧ b.op.writes = wr

theorem Touch.before_fail (hit : Touch r.fail l wr) : Touch r l wr := by
  simpa [Touch,StepOut.fail] using hit

theorem Touch.source (v : Valid Eₜ s r z) (hit : Touch r l wr) : Marked text.program s wr l := by
  rcases hit with ⟨st,hs,b,hb,hl,rfl⟩|⟨u,hu,b,hb,hl,rfl⟩
  · exact (marked rfl v).1 _ hs _ hb _ hl
  exact (marked rfl v).2 _ hu _ hb _ hl

theorem Touch.own {k j : Nat} {b : Access Loc Empty .thread}
    (ev : (r.own[k]?).bind (·[j]?) = some (.acc b)) (mem : l ∈ b.fp) : Touch r l b.op.writes := by
  obtain ⟨st,hs,he⟩ := Option.bind_eq_some_iff.mp ev
  exact .inl ⟨st,List.mem_of_getElem? hs,b,List.mem_of_getElem? he,mem,rfl⟩

private theorem not_one (v : Took Eₜ s (.bar (.imm 1) (.imm 128) .sync) r z)
    (hit : Touch r (.bar c 2) wr) : False := by
  obtain ⟨told,pick,step⟩ := v
  have cnt : (Eₜ).barCount 128 true = some 128 := by simp [Env.barCount]
  simp only [Instr.step,TState.val,show s.barId Eₜ (.imm 1) = some 1 by rfl,
    show 128 % 2^32 = 128 by rfl,show (BarForm.sync (R := Nat) != .arrive) = true by rfl,
    cnt,Option.bind_eq_bind,Option.bind_some,Option.pure_def] at step
  rcases meetStep_cases step with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;>
    simp [Touch,syncEvs,meetEv,barEvs,env_meet,env_bar] at hit

private theorem bar_site (v : Valid Eₜ s r z) (hit : Touch r (.bar c 2) wr) :
    s.pc = 366 ∨ s.pc = 647 := by
  have sites : Static.lines (fun p gi => match gi.2 with
    | .bar (.imm 1) (.imm 128) .sync => true
    | .bar .. => p == 366 || p == 647
    | _ => true) 0 text.program.body = true := by by_reduction
  obtain ⟨g,b,n,f,line⟩ := hit.source v
  have ok := Static.lines.get sites line
  rw [Nat.zero_add] at ok
  by_contra! bad
  have one : b = .imm 1 ∧ n = .imm 128 ∧ f = .sync := by
    dsimp only at ok
    split at ok
    · exact Instr.bar.inj (by assumption : Instr.bar b n f = .bar (.imm 1) (.imm 128) .sync)
    · simp [bad.1,bad.2] at ok
    · rename_i no; exact (no _ _ _ rfl).elim
  obtain ⟨rfl,rfl,rfl⟩ := one
  change (Eₜ).code[s.pc]? = _ at line
  rw [Valid,line] at v
  rcases post_of_step v with ⟨_,took⟩|⟨_,rfl,_⟩
  · exact not_one took hit
  simp [Touch] at hit

variable (h : Contract ℓ text.program) (a : ℓ.Admits text.program)
  (hi : (ℓ.prog text.program).Issued issued)
  {stop : Thread ℓ → Nat} (hx : Window ℓ text.program issued X stop) (ad : X.Admitted)

include h a hi hx ad in
theorem attendance (t : Thread ℓ) : ∃ n : Nat, ∀ (i : Nat) r, i ≤ stop t → (issued t)[i]? = some r →
    ∀ c wr, Touch r (.bar c 2) wr →
      i = n ∧ t.2.val < 160 ∧
      (t.2.val = 0 → ∃ j < i, ∃ q, (issued t)[j]? = some q ∧ Grant t q) ∧
      ∃ s z, Took ((ℓ.prog text.program).env t) s (.bar (.imm 2) (.imm 160) .sync) r z := by
  obtain ⟨ps,tail,x,eq,early,ans,split⟩ := before h a hi hx ad t
  refine ⟨ps.length,fun i r limit read c wr hit => ?_⟩
  rw [eq] at read
  by_cases lt : i < ps.length
  · rw [List.getElem?_append_left lt] at read
    have no := earlier_no_gate h a early ans lt
    exact ((bar_site (x.step read) hit).elim no.1 no.2).elim
  rw [List.getElem?_append_right (by omega)] at read
  rcases split with rfl|⟨q,rest,b,u,rfl,site,v,more⟩
  · simp at read
  have gate : (x.st ps.length).pc = 366 ∨ (x.st ps.length).pc = 647 := by
    rcases site with yes|last
    · exact yes
    have same : i - ps.length = 0 := by omega
    rw [same] at read
    cases read
    exact bar_site v hit
  clear site
  have site := gate
  obtain ⟨ne,pc,fit,lead⟩ := reached_gate h a early ans site v
  cases sub : i - ps.length with
  | zero =>
    rw [sub] at read
    cases read
    refine ⟨by omega,?_,fun zero => ?_,_,_,at_barrier site v⟩
    · have := h.threads; have := t.2.isLt
      unfold kind at ne; split_ifs at ne <;> omega
    obtain ⟨j,hj,y,at_,ok⟩ := lead zero
    exact ⟨j,by omega,y,by rw [eq,List.getElem?_append_left hj,at_],ok⟩
  | succ j =>
    rw [sub,List.getElem?_cons_succ] at read
    obtain rfl | ⟨q,s,z,past,v',rfl|rfl⟩ := (past_start ne pc fit site v).record h more read
    · simp [Touch,StepOut.fail] at hit
    · obtain ⟨_,_,line,_⟩ := stepFacts v'
      obtain ⟨n,m,_⟩ := past.address h line
      exact ((bar_site v' hit).elim n m).elim
    · obtain ⟨_,_,line,_⟩ := stepFacts v'
      obtain ⟨n,m,_⟩ := past.address h line
      exact ((bar_site v' hit.before_fail).elim n m).elim

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.attendance
