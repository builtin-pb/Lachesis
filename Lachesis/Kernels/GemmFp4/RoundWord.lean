import Kernels.GemmFp4.Stall

/-! # The three cluster barrier words count arrivals

This classification uses the entire run, including any instructions
issued beyond a stalled lane's first uncompleted event. -/
namespace Lachesis.GemmFp4
open Front Warp Exec
open Flow (State Took)
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc} {u n : Nat}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

private theorem round_step (v : Valid Eₜ s r z) {wr : Bool}
    (loc : Marked text.program s wr (.cround u n)) :
    r.unit = [] ∧ ∀ (k j : Nat) (b : Access Loc Empty .thread), (r.own[k]?).bind (·[j]?) = some (.acc b) →
      Loc.cround u n ∈ b.fp → b.fp = [.cround u n] ∧
       ((∃ sm x, b.op = .rmw sm .rendezvousArrive none x) ∨ ∃ sm m x, b.op = .read sm (.wait (.reached m)) x) := by
  obtain ⟨g,i,line,which⟩ := loc
  change (Eₜ).code[s.pc]? = _ at line
  rw [Valid,line] at v
  rcases post_of_step v with ⟨_,told,pick,step⟩|⟨_,rfl,_⟩
  swap; · simp
  cases i <;> cases which
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,step⟩ := step
    rcases meetStep_cases step with ⟨_,rfl,_⟩|⟨_,rfl,_⟩
    all_goals
      refine ⟨rfl,?_⟩
      rintro (_|_|_|k) (_|_|j) b eq <;> simp [syncEvs,meetEv] at eq
      all_goals subst b; simp [env_meet, eq_comm]

theorem cluster_counted {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
    {X : Exec (ids (Thread ℓ) Nat Nat Loc) E} (hr : (ℓ.prog text.program).Runs runs)
    (hx : (ℓ.prog text.program).ExecutesUpTo runs X) (u n : Nat) : X.Counted (.cround u n) := by
  obtain ⟨name,_,_,events,_⟩ := id hx
  constructor
  · rintro w ⟨l,x,ev⟩ mem
    obtain rfl : l = .cround u n := by simpa [Exec.In,fp,ev,eq_comm] using mem
    rw [wv,ev,hx.initial_value ev]; rfl
  intro e mem real
  cases ev : X.ev e with
  | init => exact (real ⟨_,_,ev⟩).elim
  | unit i b =>
    obtain ⟨t,m,p,j,r,b₀,_,row,entry,_,eq⟩ := Prog.unit_name events ev
    simp only [Access.mk.injEq] at eq
    simp only [Exec.In,fp,ev] at mem
    rw [eq.1] at mem
    obtain ⟨ls,read,hit⟩ := Option.bind_eq_some_iff.mp entry
    obtain ⟨s,run⟩ := hr.1 t
    obtain ⟨x,_⟩ := Flow.of_run run
    have v := x.step row
    have at_ := (marked rfl v).2 _ (List.mem_of_getElem? read) _ (List.mem_of_getElem? hit) _ mem
    simp [(round_step v at_).1] at read
  | own t q k y =>
    obtain ⟨m,j,r,rfl,row,hit⟩ := hx.own_at ev
    cases y with
    | acc b =>
      simp only [Exec.In,fp,ev,Ev.fp] at mem
      obtain ⟨s,run⟩ := hr.1 t
      obtain ⟨x,_⟩ := Flow.of_run run
      have v := x.step row
      obtain ⟨ls,read,at_⟩ := Option.bind_eq_some_iff.mp hit
      have loc := (marked rfl v).1 _ (List.mem_of_getElem? read) _ (List.mem_of_getElem? at_) _ mem
      obtain ⟨where_,op⟩ := (round_step v loc).2 k j b (by rw [read]; exact at_) mem
      rcases op with ⟨sm,y,hy⟩|⟨sm,l,y,hy⟩ <;> cases b <;> simp only at where_ hy <;> subst_vars
      · exact .inl ⟨_,_,_,_,_,ev⟩
      exact .inr (.inr ⟨_,_,_,_,_,_,rfl⟩)
    | meet l o ins =>
      obtain rfl : l = .cround u n := by simpa [Exec.In,fp,ev,Ev.fp,eq_comm] using mem
      exact .inr (.inl ⟨_,_,_,_,_,rfl⟩)
    | _ => simp [Exec.In,fp,ev,Ev.fp] at mem

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.cluster_counted
