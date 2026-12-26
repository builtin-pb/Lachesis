import Kernels.GemmFp4.Exchange
import Kernels.GemmFp4.Local
import Proofs.Kit.Step

/-! # The barriers with a constant count and the waits on tensor instructions -/
namespace Lachesis.GemmFp4
open Front Static
open Flow (State Took)
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000

variable {ℓ : KLaunch} {d : KDecoded} {t : Thread ℓ} {s z : State} {r : StepOut Loc}
  {issued : Thread ℓ → List (StepOut Loc)} {n bound : Nat}

/-- In the failure branch of a meeting the offer itself is visible, even though the
lane issues neither its arrival nor its wait. -/
private theorem meeting_done (same : Agreed issued t bound) (lt : n < bound)
    (read : (issued t)[n]? = some r) {v : Nat} {told : Told} {pick : Pick}
    {op : Instr Reg} {ok : Bool} {after : List (List (Ev Loc))} {u : State}
    (step : meetStep ((ℓ.prog d).env t) s op v false told pick after (some u) ok = some (r,z))
    (check : (∀ q y, told.ins q = some y → s.pc = y.site ∧ v = y.arg) → ok = true) :
    r = ⟨syncEvs ((ℓ.prog d).env t) s (op.maskAt ((ℓ.prog d).env t) s) v false told ++ after,[]⟩ ∧
      z = { u with meets := s.meets + 1 }.adv := by
  rcases meetStep_cases step with ⟨_,yes⟩ | ⟨fail,eq,_⟩
  · exact yes
  let e := (ℓ.prog d).env t
  have met : ownAt issued t n 0 0 = some (meetEv e s (op.maskAt e s) v told.ins) := by
    rw [ownAt,read,eq]; rfl
  have agree := same _ lt 0 0 _ _ _ met
  have good : MeetOk s told.ins = true := by
    simp only [MeetOk,Offers.all,List.all_eq_true,List.mem_finRange,true_implies]
    intro q
    cases y : told.ins q with
    | none => rfl
    | some o => simpa using (agree q o y).1.symm
  rw [good,check agree] at fail
  contradiction

theorem bar_line {rank tid z i k p : Nat} {f : Nat → Nat} {a b : Src Reg}
    (e : call ℓ rank tid z i k f p = .bar a b .sync) :
    ∃ x m, a = .imm x ∧ b = .imm m ∧ x < 16 ∧ 0 < m ∧ m < 2^32 ∧ m % 32 = 0 := by
  revert e
  by_lines intro e; cases e
  all_goals exact ⟨_,_,rfl,rfl,by decide,by decide,by decide,by decide⟩

private theorem bar_params {env : Env Reg Loc} {x m : Nat}
    (id : x < 16) (pos : 0 < m) (size : m < 2^32) (many : m % 32 = 0) :
    s.barId env (.imm x) = some ⟨x,id⟩ ∧ env.barCount (m % 2^32) true = some m := by
  simp only [TState.barId,TState.val,Nat.mod_eq_of_lt (show x < 2^32 by omega),id,Env.barCount,
    Nat.mod_eq_of_lt size, Nat.ne_of_gt pos,many,Option.bind_eq_bind,Option.bind_some,
    dite_true,ite_false,ite_true, and_self]

theorem sync_can {env : Env Reg Loc} {x m : Nat}
    (id : x < 16) (pos : 0 < m) (size : m < 2^32) (many : m % 32 = 0) :
    ∃ r z, Took env s (.bar (.imm x) (.imm m) .sync) r z := by
  obtain ⟨name,count⟩ := bar_params (env := env) (s := s) id pos size many
  apply can
  simp only [Instr.step,name,TState.val,Option.bind_eq_bind,Option.bind_some,show (BarForm.sync (R := Nat) != .arrive) = true by rfl,
    count,Option.pure_def,meetStep,Instr.mask,show full % 2^32 = full by rfl,full_names,guard,ite_true]
  rfl

theorem sync_done (same : Agreed issued t bound) (lt : n < bound)
    (read : (issued t)[n]? = some r) {x m : Nat} (id : x < 16) (pos : 0 < m)
    (size : m < 2^32) (many : m % 32 = 0)
    (took : Took ((ℓ.prog d).env t) s (.bar (.imm x) (.imm m) .sync) r z) :
    r.fails = false ∧ z.regs = s.regs := by
  obtain ⟨told,pick,step⟩ := took
  obtain ⟨name,count⟩ := bar_params (env := ((ℓ.prog d).env t)) (s := s) id pos size many
  simp only [Instr.step,name,TState.val,Option.bind_eq_bind,Option.bind_some,show (BarForm.sync (R := Nat) != .arrive) = true by rfl,
    count,Option.pure_def] at step
  obtain ⟨er,ez⟩ := meeting_done same lt read step (by
    intro agree
    simp only [ArgOk,Offers.all,List.all_eq_true,List.mem_finRange,true_implies]
    intro q
    cases e : told.ins q with
    | none => rfl
    | some y => simpa using (agree q y e).2.symm)
  rw [er,ez]
  exact ⟨rfl,rfl⟩

theorem tcwait_can {env : Env Reg Loc} {b : Bool} : ∃ r z, Took env s (.tcWait b) r z := by
  apply can
  simp only [Instr.step,meetStep,Instr.mask,TState.val,Option.bind_eq_bind,Option.bind_some,
    show full % 2^32 = full by rfl,full_names,guard,ite_true,Option.pure_def]
  rfl

theorem tcwait_done (same : Agreed issued t bound) (lt : n < bound)
    (read : (issued t)[n]? = some r) {b : Bool} (took : Took ((ℓ.prog d).env t) s (.tcWait b) r z) :
    r.fails = false ∧ z.regs = s.regs := by
  obtain ⟨told,pick,step⟩ := took
  rw [Instr.step] at step
  obtain ⟨er,ez⟩ := meeting_done same lt read step (fun _ => rfl)
  rw [er,ez]
  exact ⟨rfl,rfl⟩

theorem cluster_can {env : Env Reg Loc} {op : Instr Reg}
    (kind : (∃ o, op = .cluArrive o ∧ s.clu % 2 = 0) ∨ (op = .cluWait ∧ s.clu % 2 = 1)) :
    ∃ r z, Took env s op r z := by
  apply can
  rcases kind with ⟨o,rfl,ok⟩|⟨rfl,ok⟩ <;>
    simp only [Instr.step,ok,guard,ite_true,Option.pure_def,Option.bind_eq_bind,Option.bind_some,
      meetStep,Instr.mask,TState.val,show full % 2^32 = full by rfl,full_names,Option.isSome_some]

theorem cluster_done (same : Agreed issued t bound) (lt : n < bound)
    (read : (issued t)[n]? = some r) {op : Instr Reg}
    (kind : (∃ o, op = .cluArrive o ∧ s.clu % 2 = 0) ∨ (op = .cluWait ∧ s.clu % 2 = 1))
    (took : Took ((ℓ.prog d).env t) s op r z) : r.fails = false ∧ z.regs = s.regs := by
  obtain ⟨told,pick,step⟩ := took
  rcases kind with ⟨o,rfl,ok⟩|⟨rfl,ok⟩ <;>
    simp only [Instr.step,ok,guard,ite_true,Option.pure_def,Option.bind_eq_bind,Option.bind_some] at step
  all_goals
    obtain ⟨er,ez⟩ := meeting_done same lt read step (fun _ => rfl)
    rw [er,ez]
    exact ⟨rfl,rfl⟩

end Lachesis.GemmFp4
