import Kernels.FA4SplitContext.MatrixLifetimeFlow
import Kernels.FA4SplitContext.MatrixLifetimeSite

/-! # Every cell transfer has a local issuer and an explicit completion mechanism -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {y : Ev Location}

namespace Seat

variable {b : Access Location Nat .unit} {us : List (Access Location Nat .unit)}
  {op : Instr Reg} {u : Told} {v : Pick}

def Action (pc : Nat) (y : Ev Location) (wr : Bool) :=
  operated pc ∧
    ((y = .issue (if wr then .tcSt else .tcLd) ∧
       pending wr pc ∧ gateOpen pc ∧ Gate.region pc ≠ 3) ∨
     (∃ a p ws, y = .issue (.mma a p ws) ∧ Gate.region pc = 3))

private theorem placed (H : History c S p f a) (ht : t.1.val=1)
    {wr : Bool} (h : Warp.Placed (S.prog.env t) op wr (some 1,.cell x row col)) :
    t.2.1.val = x ∧ row < 128 ∧ col < 512 := by
  rcases h with ⟨win,al,n,loc,_⟩|⟨_,bar⟩|⟨idx,round⟩|alloc|wg
  · rw [History.locate] at loc
    obtain ⟨l,hl,h⟩ := Option.map_eq_some_iff.mp loc
    obtain rfl : l = .cell x row col := (Prod.mk.inj h).2
    have data := Realizable.Layout.locate hl
    have where_ : win = .sp .tmem := by
      unfold Realizable.Layout.Data at data
      split at data
      · assumption
      simp [Realizable.Byte] at data
    rw [where_] at hl
    simp only [KLaunch.locate,Vars.locateIn] at hl
    split at hl
    · rename_i lim
      cases hl
      exact ⟨rfl,lim.1,lim.2⟩
    contradiction
  · simp [History.bar] at bar
  · rw [Launches.env_own,Launches.late] at round
    split at round <;> exact nomatch (Prod.mk.inj round).2
  · rw [allocator H ht] at alloc
    exact nomatch (Prod.mk.inj (Option.some.inj alloc)).2
  rw [Launches.env_own,Launches.late] at wg
  split at wg <;> exact nomatch (Prod.mk.inj (Option.some.inj wg)).2

private theorem issue {addr : Nat} {kind : AsyncOp} {ls : List (Access Location Nat .unit)}
    {end_ : State}
    (step : tcIssue (S.prog.env t) s op addr u v kind ls end_ = some (r,z))
    (mark : (r.own[0]?).bind (·[j]?) = some y) (hu : us ∈ r.unit) :
    us = ls ∧ y = .issue kind := by
  obtain ⟨⟨r',s'⟩,hr,h⟩ := Option.bind_eq_some_iff.mp step
  cases h
  refine ⟨List.mem_singleton.mp hu,?_⟩
  exact List.mem_singleton.mp (List.mem_of_getElem? (show [Ev.issue kind][j]? = some y from mark))

variable (H : History c S p f a) (ht : t.1.val=1)
include H ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem classify (good : routes s.pc op) (cover : covered s.pc op)
    (step : Instr.step (S.prog.env t) s u v op = some (r,z))
    (mark : (r.own[0]?).bind (·[j]?) = some y)
    (hu : us ∈ r.unit) (hb : b ∈ us) (mem : (some 1,Loc.cell x row col) ∈ b.fp) :
    Action s.pc y b.op.writes ∧ b.op.obj=false := by
  unfold routes at good
  rcases Bool.or_eq_true_iff.mp good with plain'|good
  · exact ((independent_step H ht plain' step).unit _ hu _ hb _ mem x row col rfl).elim
  have busy : r.unit ≠ [] := by intro h; rw [h] at hu; contradiction
  split at good
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,q⟩ := step
    exact (busy (tcStep_unit q)).elim
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,_,_,h⟩ := step
    obtain ⟨rfl,rfl⟩ := issue h mark hu
    obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp hb
    simp only [covered,Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq] at cover
    exact ⟨⟨cover.1.1.1,.inl ⟨rfl,cover.1.1.2,cover.1.2,fun h => Bool.false_ne_true (cover.2.symm.trans (Nat.beq_eq.mpr h))⟩⟩,rfl⟩
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨a,_,_,_,_,_,_,_,_,units,rfl,_⟩ := step
    have which : y = .issue a.issue := by
      obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp mark
      cases hs
      obtain ⟨_,_,eq⟩ := List.mem_map.mp (List.mem_of_getElem? hj)
      exact eq.symm
    simp only [covered,Bool.and_eq_true,Nat.beq_eq] at cover
    refine ⟨⟨cover.1,.inr ⟨a.d,(a.m,a.n),_,which,cover.2⟩⟩,?_⟩
    obtain ⟨_,_,eq⟩ := mapM_mem units us hu
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at eq
    obtain ⟨_,_,_,_,_,_,rfl⟩ := eq
    rcases List.mem_append.mp hb with read|write
    · obtain ⟨⟨⟨_,_⟩,_⟩,_,rfl⟩ := List.mem_map.mp read
      rfl
    split at write
    · contradiction
    cases List.mem_singleton.mp write
    rfl
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,_,_,_,_,q⟩ := step
    exact (busy (tcStep_unit q)).elim
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,h⟩ := step
    obtain ⟨rfl,rfl⟩ := issue h mark hu
    obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp hb
    simp only [covered,Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq] at cover
    exact ⟨⟨cover.1.1.1,.inl ⟨rfl,cover.1.1.2,cover.1.2,fun h => Bool.false_ne_true (cover.2.symm.trans (Nat.beq_eq.mpr h))⟩⟩,rfl⟩
  · exact ((bulk_far H ht step).unit _ hu _ hb _ mem x row col rfl).elim
  contradiction

private theorem valid_unit (lt : s.pc < 5309) (hv : Valid (S.prog.env t) s r z)
    (mark : (r.own[0]?).bind (·[j]?) = some y)
    (hu : us ∈ r.unit) (hb : b ∈ us) (mem : (some 1,Loc.cell x row col) ∈ b.fp) :
    (t.2.1.val = x ∧ row < 128 ∧ col < 512) ∧ Action s.pc y b.op.writes ∧ b.op.obj=false := by
  obtain ⟨_,code,_⟩ := decoded_step H ht (.inl hv)
  have good := (routing lt).1
  have cover := (flow lt).1
  generalize hline : lineAt s.pc = line at code good cover
  obtain ⟨g,op⟩ := line
  unfold Valid at hv
  rw [code] at hv
  rcases post_of_step hv with ⟨_,u,v,h⟩|⟨_,rfl,_⟩
  · obtain ⟨hp,hm⟩ := Tile.plain H ht
    have at_ := (Warp.instr_fp hp h hm).1 _ hu _ hb _ mem
    exact ⟨placed H ht at_,classify H ht good cover h mark hu hb mem⟩
  contradiction

theorem unit_action (lt : s.pc < 5309) (step : Next (S.prog.env t) s r z)
    (mark : (r.own[0]?).bind (·[j]?) = some y)
    (hu : us ∈ r.unit) (hb : b ∈ us) (mem : (some 1,Loc.cell x row col) ∈ b.fp) :
    (t.2.1.val = x ∧ row < 128 ∧ col < 512) ∧ Action s.pc y b.op.writes ∧ b.op.obj=false := by
  rcases step with hv|bad
  · exact valid_unit H ht lt hv mark hu hb mem
  cases bad with
  | error => contradiction
  | @unset _ _ r' _ full' _ _ _ _ hv _ =>
    have busy : r'.unit ≠ [] := by intro he; exact List.ne_nil_of_mem hu he
    have nonempty : r'.own ≠ [] := by
      obtain ⟨_,_,eq⟩ := hv.issueAlone busy
      rw [eq]
      simp
    rw [StepOut.fail,List.getElem?_append_left (List.length_pos_iff.mpr nonempty)] at mark
    exact valid_unit H ht (s:={s with regs:=full'}) lt hv mark hu hb mem

end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.unit_action
