import Kernels.FA4SplitContext.MatrixCellObject
import Kernels.FA4SplitContext.MatrixCellGrant
import Kernels.FA4SplitContext.MatrixRoomOwner

/-! # Only the leader of the matrix warp touches cells synchronously -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {y : Ev Location}

namespace Seat

variable {a' : Access Location Empty .thread} {op : Instr Reg} {u : Told} {v : Pick}
  {addr : Nat} {stages : List (List (Ev Location))}
  {cells' : List Location}

def Site (t : S.Thread) (pc : Nat) (r : Record) :=
  (S.prog.env t).leads = true ∧ Room.sitePC pc ∧
    ∃ m arg ins, (r.own[0]?).bind (·[0]?) =
      some (.meet ((S.prog.env t).meet full m) ⟨pc,arg⟩ ins)

def Touch (r : Record) :=
  ∃ st ∈ r.own, ∃ a, Ev.acc a ∈ st ∧ ∃ x row col, (some 1,Loc.cell x row col) ∈ a.fp

theorem Touch.far (hit : Touch r)
    (own : ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → ∀ l ∈ a.fp, Away l) : False := by
  obtain ⟨st,hs,a,ha,x,i,j,mem⟩ := hit
  exact own st hs a ha _ mem x i j rfl

private theorem sync (mask : op.mask = some (.imm full)) (pc : Room.sitePC s.pc)
    (step : meetStep (S.prog.env t) s op addr false u v stages (some s)
      (ArgOk addr u.ins) = some (r,z))
    (who : (S.prog.env t).leads = true ∨
      ∀ st ∈ stages, ∀ a, Ev.acc a ∈ st → ∀ l ∈ a.fp, Away l)
    (hit : Touch r) : Site t s.pc r := by
  simp only [meetStep,mask,show s.val (S.prog.env t) (.imm full) = some full from rfl,
    Option.bind_eq_bind,Option.bind_some,guard,show full % 2^32 = full from rfl,
    show full.testBit (S.prog.env t).lane = true from allLanes _,
    ↓reduceIte,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  rw [← step.1] at hit ⊢
  cases good : MeetOk s u.ins && ArgOk addr u.ins <;> rw [good] at hit
  · exact (hit.far (by simp [StepOut.fail,meetEv])).elim
  rcases who with lead|away
  · exact ⟨lead,pc,_,_,_,rfl⟩
  apply False.elim
  apply hit.far
  intro st hst a ha
  rcases List.mem_append.mp hst with early|later
  · simp only [syncEvs,List.mem_cons,List.not_mem_nil,or_false] at early
    rcases early with rfl|rfl <;> simp [meetEv] at ha <;> subst a <;> simp [History.meet,Away]
  exact away _ later _ ha

private theorem tc {a : AsyncOp} {us : List (Access Location Nat .unit)} {end_ : State}
    (step : tcIssue (S.prog.env t) s op addr u v a us end_ = some (r,z))
    (hit : Touch r) : False := by
  obtain ⟨⟨r',s'⟩,hr,h⟩ := Option.bind_eq_some_iff.mp step
  cases h
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at hr
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := hr
  apply hit.far
  cases good : MeetOk s u.ins && ArgOk addr u.ins <;>
    simp [syncEvs,meetEv,StepOut.fail,Away,History.meet]

variable (H : History c S p f a) (ht : t.1.val = 1)
include H ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem check (good : routes s.pc op) (auth : Room.site s.pc op)
    (step : Instr.step (S.prog.env t) s u v op = some (r,z)) (hit : Touch r) :
    Site t s.pc r := by
  unfold routes at good
  rcases Bool.or_eq_true_iff.mp good with plain'|good
  · exact (hit.far (independent_step H ht plain' step).own).elim
  split at good
  · rename_i dst cols _
    have D := device H ht
    have side : (S.prog.env t).side = 0 := by unfold Env.side; rw [D.single]; rfl
    have sides : (S.prog.env t).sides = some [.own] := by unfold Env.sides; rw [D.single]
    simp only [Instr.step,allocator H ht,side,D.single,sides,tcStep,Option.bind_eq_bind,Option.bind_some,
      show ((0 : Nat) == 1) = false from rfl,Bool.false_eq_true,↓reduceIte,Option.toList_none,
      List.map_nil,List.nil_append,List.append_nil] at step
    obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp go
    obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp go
    obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp go
    have pc : Room.sitePC s.pc := .inl (Nat.beq_eq.mp auth)
    split at go
    · rename_i lead
      obtain ⟨_,_,mid⟩ := Option.bind_eq_some_iff.mp go
      exact sync (op:=.alloc dst cols) rfl pc mid (.inl lead) hit
    exact sync (op:=.alloc dst cols) rfl pc go (.inr (by simp [History.meet,Away])) hit
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,_,_,h⟩ := step
    exact (tc h hit).elim
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := step
    exact (hit.far (by simp)).elim
  · rename_i dst cols _
    have D := device H ht
    have side : (S.prog.env t).side = 0 := by unfold Env.side; rw [D.single]; rfl
    simp only [Instr.step,allocator H ht,side,tcStep,Env.peerWait,D.single,Option.isSome_none,
      Bool.and_false,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,Option.bind_some,List.append_nil] at step
    obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp go
    obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp go
    have pc : Room.sitePC s.pc := .inr (.inr (Nat.beq_eq.mp good))
    split at go
    · rename_i lead
      obtain ⟨_,_,mid⟩ := Option.bind_eq_some_iff.mp go
      exact sync (op:=.dealloc dst cols) rfl pc mid (.inl lead) hit
    exact sync (op:=.dealloc dst cols) rfl pc go (.inr (by simp)) hit
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,h⟩ := step
    exact (tc h hit).elim
  · exact (hit.far (bulk_far H ht step).own).elim
  contradiction

private theorem valid (lt : s.pc < 5309) (hv : Valid (S.prog.env t) s r z) (hit : Touch r) :
    Site t s.pc r := by
  obtain ⟨_,code,_⟩ := decoded_step H ht (.inl hv)
  have good := (routing lt).1
  generalize hline : lineAt s.pc = line at code good
  obtain ⟨g,op⟩ := line
  have auth := Room.authorized H ht code
  unfold Valid at hv
  rw [code] at hv
  rcases post_of_step hv with ⟨_,u,v,h⟩|⟨_,rfl,_⟩
  · exact check H ht good auth h hit
  exact (hit.far (by simp)).elim

theorem issued (lt : s.pc < 5309) (step : Next (S.prog.env t) s r z)
    (hit : Touch r) : Site t s.pc r := by
  rcases step with hv|bad
  · exact valid H ht lt hv hit
  cases bad with
  | error => exact (hit.far (by simp [StepOut.fail])).elim
  | @unset _ _ r' _ full' _ _ _ _ hv _ =>
    obtain ⟨st,hs,b,hb,mem⟩ := hit
    rcases List.mem_append.mp hs with good|fail
    · obtain ⟨lead,site,m,arg,ins,h⟩ :=
        valid H ht (s:={s with regs:=full'}) lt hv ⟨st,good,b,hb,mem⟩
      exact ⟨lead,site,m,arg,ins,by
        rw [StepOut.fail,List.getElem?_append_left (List.length_pos_of_mem good)]
        exact h⟩
    obtain rfl := List.mem_singleton.mp fail
    simp at hb

end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.issued
