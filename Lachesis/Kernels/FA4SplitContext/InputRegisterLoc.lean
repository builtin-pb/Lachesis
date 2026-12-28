import Kernels.FA4SplitContext.FBarClear
import Kernels.FA4SplitContext.FStep

/-! # The only access to a register round is its issuing thread's update

Remove the warpgroup word from the environment of any other instruction.
Its step is unchanged. The footprint theorem then separates both the
thread and unit stages. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Reg
open Front Flow Warp
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {s z : State} {r : Record} {u : Told} {v : Pick}
  {op : Instr Front.Reg} {x g k j pc : Nat} {wr : Bool}

def word (t : S.Thread) := (some 1,Loc.wg t.2.1.val (t.2.2.val/128))
def charge (t : S.Thread) (pc : Nat) (v : Val) : Access Location Empty .thread :=
  ⟨[word t],.rmw .weak (.wg pc ((S.prog.env t).tid%wgThreads) (S.prog.env t).wgLanes) none v⟩

structure Shape (t : S.Thread) (pc : Nat) (r : Record) : Prop where
  unit : ∀ us ∈ r.unit, ∀ b ∈ us, ∀ x g, (some 1,Loc.wg x g) ∉ b.fp
  own : ∀ ⦃k j⦄ ⦃b : Access Location Empty .thread⦄ ⦃x g⦄,
    (r.own[k]?).bind (·[j]?) = some (.acc b) → (some 1,Loc.wg x g) ∈ b.fp →
    (lineAt pc).2 = .setmaxnreg ∧ k=2 ∧ j=0 ∧ t.2.1.val=x ∧ t.2.2.val/128=g ∧
      ∃ v, b=charge t pc v

private def hide (e : Env Front.Reg Location) := { e with wg := none }

private def noSpin : Instr Front.Reg → Bool
  | .spin .. | .casSpin .. => false
  | _ => true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem clear :
    (List.range 5311).all (fun i => noSpin (lineAt i).2) := by decide +kernel

set_option maxHeartbeats 1200000 in
private theorem unchanged (e : Env Front.Reg Location) (h : op ≠ .setmaxnreg) (quiet : noSpin op) :
    Instr.step (hide e) s u v op = Instr.step e s u v op := by
  cases op <;> first | rfl | contradiction

private theorem excluded :
    ¬Placed (hide (S.prog.env t)) op wr (some 1,Loc.wg x g) := by
  rintro (⟨_,_,_,loc,_⟩|⟨_,bar⟩|⟨m,round⟩|alloc|wg)
  · simp only [hide,History.locate] at loc
    obtain ⟨l,hl,h⟩ := Option.map_eq_some_iff.mp loc
    have eq := (Prod.mk.inj h).2
    change l = _ at eq
    subst l
    have data := Realizable.Layout.locate hl
    simp [Realizable.Layout.Data,Realizable.Cell,Realizable.Byte] at data
  · simp [hide,History.bar] at bar
  · change _ = (S.prog.env t).round m at round
    rw [Launches.env_own,Launches.late] at round
    split at round <;> exact nomatch (Prod.mk.inj round).2
  · have eq : (S.prog.env t).alloc = (S.launches[t.1].ℓ.env S.launches[t.1].d
        t.2.1.val t.2.2.val).alloc.map (some t.1.val,·) := by
      rw [Launches.env_own,Launches.late]
      split <;> rfl
    simp only [hide,eq] at alloc
    obtain ⟨l,hl,h⟩ := Option.map_eq_some_iff.mp alloc
    obtain ⟨_,_,rfl⟩ := KLaunch.env_alloc hl
    exact nomatch (Prod.mk.inj h).2
  contradiction

private theorem Shape.failed (ok : Shape t pc r) : Shape t pc r.fail := by
  refine ⟨ok.unit,?_⟩
  intro k j b x g hb
  by_cases lt : k < r.own.length
  · rw [StepOut.fail,List.getElem?_append_left lt] at hb
    exact ok.own hb
  rw [StepOut.fail,List.getElem?_append_right (by omega)] at hb
  obtain ⟨st,hk,hj⟩ := Option.bind_eq_some_iff.mp hb
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hk)
  have bad := List.mem_of_getElem? hj
  simp at bad

variable (H : History c S p f a) (ht : t.1.val=1)
include H ht

private theorem other (h : op ≠ .setmaxnreg) (quiet : noSpin op)
    (step : Instr.step (S.prog.env t) s u v op = some (r,z)) : Shape t pc r := by
  obtain ⟨hp,hm⟩ := plain H ht
  rw [←unchanged _ h quiet] at step
  have cover := instr_fp (env:=hide (S.prog.env t)) hp step hm
  refine ⟨fun us hu b hb x g hit => excluded (cover.1 us hu b hb _ hit),?_⟩
  intro k j b x g hb hit
  obtain ⟨_,_,_,_,_,_,eq,_⟩ := cover.meetAt (fun _ => excluded) hb hit
  simp [hide,History.meet] at eq

private theorem payment (e : Env Front.Reg Location) (a : State) (told : Told)
    (he : e=S.prog.env t) (site : (lineAt a.pc).2 = .setmaxnreg) :
    Shape t a.pc ⟨syncEvs e a full 0 false told ++ [[.acc (charge t a.pc (told.own 2))]],[]⟩ := by
  subst e
  refine ⟨by simp,?_⟩
  intro k j b x g hb hit
  obtain ⟨st,hk,hj⟩ := bind_getElem_mem hb
  have le : k < 3 := (List.getElem?_eq_some_iff.mp hk).1
  interval_cases k <;> simp [syncEvs] at hk <;> subst st
  · have got := List.mem_of_getElem? hj
    simp [meetEv] at got
    subst b
    simp [History.meet] at hit
  · have got := List.mem_of_getElem? hj
    simp at got
    subst b
    simp [History.meet] at hit
  obtain rfl : j=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
    (show j < 1 from (List.getElem?_eq_some_iff.mp hj).1))
  obtain rfl := Ev.acc.inj (Option.some.inj hj)
  simp [charge,word] at hit
  exact ⟨site,rfl,rfl,hit.1.symm,hit.2.symm,_,rfl⟩

private theorem adjust (site : (lineAt s.pc).2 = .setmaxnreg)
    (step : Instr.step (S.prog.env t) s u v .setmaxnreg = some (r,z)) :
    Shape t s.pc r := by
  have wg : (S.prog.env t).wg = some (word t) := by
    rw [Launches.env_own,Launches.late]
    split <;> exact congrArg (fun x => some (some x,Loc.wg t.2.1.val (t.2.2.val/128))) ht
  simp only [Instr.step,wg,Option.bind_eq_bind,Option.bind_some,meetStep,
    show (Instr.setmaxnreg (R:=Front.Reg)).mask = some (.imm full) from rfl,
    show s.val (S.prog.env t) (.imm full) = some full from rfl,
    guard,show full % 2^32 = full from rfl,
    show full.testBit (S.prog.env t).lane = true from Prepare.allLanes _,
    ↓reduceIte,Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_true] at step
  rw [←step.1]
  cases eq : MeetOk s u.ins
  · exact ⟨by simp [StepOut.fail],by
      intro k j b x g hb
      cases k with
      | zero => cases j <;> simp [StepOut.fail,meetEv] at hb
      | succ k => cases k <;> cases j <;> simp [StepOut.fail,meetEv] at hb⟩
  exact payment H ht _ s u rfl site

private theorem valid (step : Valid (S.prog.env t) s r z) : Shape t s.pc r := by
  obtain ⟨g,op,code,_⟩ := Warp.stepFacts step
  unfold Valid at step
  rw [code] at step
  rcases post_of_step step with ⟨_,_,_,doit⟩ | ⟨_,rfl,_⟩
  · by_cases eq : op=.setmaxnreg

    · subst op
      exact adjust H ht (by rw [(line_of H ht code).2]) doit
    obtain ⟨lt,he⟩ := line_of H ht code
    have quiet := List.all_eq_true.mp clear _ (List.mem_range.mpr lt)
    rw [he] at quiet
    exact other H ht eq quiet doit
  exact ⟨by simp,by intro k j b x g hb; simp at hb⟩

theorem shape (step : Next (S.prog.env t) s r z) : Shape t s.pc r := by
  rcases step with ok|failed
  · exact valid H ht ok
  cases failed with
  | error => exact Shape.failed ⟨by simp,by intro k j b x g hb; simp at hb⟩
  | unset _ _ _ ok _ => have yes := valid H ht ok; exact Shape.failed yes

end Lachesis.FA4SplitContext.Tile.Input.Reg
#print axioms Lachesis.FA4SplitContext.Tile.Input.Reg.shape
