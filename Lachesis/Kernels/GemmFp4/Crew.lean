import Kernels.GemmFp4.Attendance

/-! # Counting at most one arrival per lane, with the allocation before lane zero's -/
namespace Lachesis.GemmFp4
open Front Warp Exec
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 1700000
variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc}
  {issued : Thread ℓ → List (StepOut Loc)} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {l : Loc} {wr : Bool} {c : Nat}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

private theorem bar_form (h : Contract ℓ text.program) (v : Took Eₜ s (.bar (.imm 2) (.imm 160) .sync) r z) :
    r.unit = [] ∧ ∀ k j (b : Access Loc Empty .thread), (r.own[k]?).bind (·[j]?) = some (.acc b) →
      ∀ c, Loc.bar c 2 ∈ b.fp →
      b.fp = [.bar c 2] ∧ (b.op.writes → t.1.val = c ∧ k = 2 ∧ j = 0 ∧ ∃ y,
        b.op = .rmw (.strong (.relaxed,.release) .cta) (.bar (160,none) 0 160 1) none y) := by
  obtain ⟨told,pick,step⟩ := v
  have cnt : (Eₜ).barCount 160 true = some 160 := by simp [Env.barCount]
  have one : weight Eₜ = 1 := by
    rw [weight,Warp.peers (by rw [h.threads])]
    split <;> rfl
  simp only [Instr.step,TState.val,show s.barId Eₜ (.imm 2) = some 2 by rfl,
    show 160 % 2^32 = 160 by rfl,show (BarForm.sync (R := Nat) != .arrive) = true by rfl,
    cnt,Option.bind_eq_bind,Option.bind_some,Option.pure_def] at step
  rcases meetStep_cases step with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> refine ⟨rfl,?_⟩
  all_goals
    intro k j b eq
    rcases k with _|_|_|_|k <;> rcases j with _|_|j <;>
      simp [syncEvs,barEvs,meetEv,one,env_bar,env_meet] at eq
    all_goals subst b; simp [Op.writes]

variable (h : Contract ℓ text.program) (a : ℓ.Admits text.program)
  (hi : (ℓ.prog text.program).Issued issued)
  {stop : Thread ℓ → Nat} (hx : Window ℓ text.program issued X stop) (ad : X.Admitted)
include h a hi hx ad

theorem participants : Participants issued X := by
  classical
  choose n check using attendance h a hi hx ad
  obtain ⟨name,inj,_,ev,_⟩ := hx.events
  have info {t : Thread ℓ} {i k j : Nat} {b : Access Loc Empty .thread} {c : Nat}
      (limit : i ≤ stop t) (hit : ownAt issued t i k j = some (.acc b)) (mem : Loc.bar c 2 ∈ b.fp) :
      b.fp = [.bar c 2] ∧ (b.op.writes → t.1.val = c ∧ k = 2 ∧ j = 0 ∧ i = n t ∧ t.2.val < 160 ∧
        (t.2.val = 0 → ∃ j < i, ∃ q, (issued t)[j]? = some q ∧ Grant t q) ∧
        ∃ y, b.op = .rmw (.strong (.relaxed,.release) .cta) (.bar (160,none) 0 160 1) none y) := by
    obtain ⟨r,read,at_⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨e,lt,lead,_,_,v⟩ := check t i r limit read c _ (Touch.own at_ mem)
    obtain ⟨fp,more⟩ := (bar_form h v).2 k j b at_ c mem
    refine ⟨fp,fun wr => ?_⟩
    obtain ⟨c',k',j',op⟩ := more wr
    exact ⟨c',k',j',e,lt,lead,op⟩
  have unit {w : E} {i b} (he : X.ev w = .unit i b) {c : Nat} (mem : X.In w (.bar c 2)) : False := by
    obtain ⟨t,k,u,j,r,b0,_,read,hit,index,hb⟩ := Prog.unit_name ev he
    simp only [Access.mk.injEq] at hb
    simp only [Exec.In,Exec.fp,he] at mem
    rw [hb.1] at mem
    simp only [Option.bind_eq_some_iff] at hit
    obtain ⟨us,hu,hj⟩ := hit
    obtain ⟨_,_,_,_,_,v⟩ := check t k r (hx.unit ev index) read c b0.op.writes
      (.inr ⟨us,List.mem_of_getElem? hu,b0,List.mem_of_getElem? hj,mem,rfl⟩)
    simp [(bar_form h v).1] at hu
  have counted {t : Thread ℓ} {w : E} {i : Nat} (ar : Arrived X t w i) :
      name w = .own t (n t) 2 0 ∧
        (t.2.val = 0 → ∃ j < i, ∃ q, (issued t)[j]? = some q ∧ Grant t q) := by
    obtain ⟨_,he⟩ := ar
    obtain ⟨m,j,eq,nm,at_⟩ := Prog.own_name ev he
    cases eq
    obtain ⟨_,_,rfl,idx,_,lead,_⟩ := (info (c := t.1.val) (hx.past he) at_ List.mem_cons_self).2 rfl
    exact ⟨by rw [nm,idx],lead⟩
  refine ⟨?_,?_,fun _ _ _ _ _ e f => inj ((counted e).1.trans (counted f).1.symm),fun _ _ _ zero e => (counted e).2 zero⟩
  · intro c w l mem hl
    cases he : X.ev w with
    | unit => exact (unit he mem).elim
    | init => simp [Exec.In,Exec.fp,he] at mem hl; exact hl.trans mem.symm
    | own t rr k x =>
      obtain ⟨_,_,rfl,_,at_⟩ := Prog.own_name ev he
      cases x with
      | acc b =>
        simp only [Exec.In,Exec.fp,he,Ev.fp] at mem hl
        rw [(info (hx.past he) at_ mem).1] at hl
        exact List.mem_singleton.mp hl
      | meet => simp [Exec.In,Exec.fp,he,Ev.fp] at mem hl; exact hl.trans mem.symm
      | _ => simp [Exec.In,Exec.fp,he,Ev.fp] at mem
  · intro c w real written mem
    cases he : X.ev w with
    | unit => exact (unit he mem).elim
    | init => exact (real ⟨_,_,he⟩).elim
    | own t rr k x =>
      obtain ⟨i,j,rfl,_,at_⟩ := Prog.own_name ev he
      cases x with
      | acc b =>
        simp only [Exec.In,Exec.fp,he,Ev.fp] at mem
        simp only [Exec.Writes,Exec.acc?,he,Option.any_some,writes_mapR] at written
        obtain ⟨fp,more⟩ := info (hx.past he) at_ mem
        obtain ⟨rfl,rfl,_,_,small,_,y,op⟩ := more written
        refine ⟨t,i,rfl,small,y,?_⟩
        cases b
        simp only at fp op
        subst_vars
        exact he
      | _ => simp [Exec.Writes,Exec.acc?,he] at written
end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.participants
