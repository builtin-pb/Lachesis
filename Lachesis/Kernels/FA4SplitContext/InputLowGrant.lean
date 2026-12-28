import Kernels.FA4SplitContext.MatrixShield
import Kernels.FA4SplitContext.MatrixRoomOrder
import Kernels.FA4SplitContext.MatrixRoomOwner
import Kernels.FA4SplitContext.CorrWriterSite

/-! # The shared store and allocator request belong to one instruction -/
namespace Lachesis.FA4SplitContext.Tile.Input.Bottom
open Front Flow Matrix Prepare
local notation "byte" => Corr.Fix.Output.atByte
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick} {i n : Nat}

def Announced (t : S.Thread) (r : Record) : Prop :=
  ∀ ⦃k j : Nat⦄ ⦃b : Access Location Empty .thread⦄,
    (r.own[k]?).bind (·[j]?) = some (.acc b) →
    ∀ ⦃x o⦄, byte x o ∈ b.fp →
    k=4 ∧ r.own[4]?=some [.acc b] ∧ ∃ d v, b=⟨shared t.2.1.val 312 4,.write .weak (32*d)⟩ ∧
      (r.own[2]?).bind (·[0]?) = some (Room.ask t.2.1.val d v)

theorem Announced.fail (h : Announced t r) : Announced t r.fail := by
  intro k j b hit x o mem
  change ((r.own ++ [[.fail]])[k]?).bind _ = _ at hit
  by_cases lt : k < r.own.length
  · rw [List.getElem?_append_left lt] at hit
    obtain ⟨rfl,one,d,v,rfl,ask⟩ := h hit mem
    refine ⟨rfl,?_,d,v,rfl,?_⟩
    · rw [StepOut.fail,List.getElem?_append_left lt]
      exact one
    rw [StepOut.fail,List.getElem?_append_left (by omega : 2 < r.own.length)]
    exact ask
  rw [List.getElem?_append_right (by omega)] at hit
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hit
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hs)
  cases List.mem_singleton.mp (List.mem_of_getElem? hj)

private theorem refused (s : State) (u : Told) :
    Announced t (StepOut.fail ⟨[[meetEv (S.prog.env t) s full (Nat.pair 512 1336) u.ins]],[]⟩) := by
  apply Announced.fail
  intro k j b hit
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hit
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hs)
  cases List.mem_singleton.mp (List.mem_of_getElem? hj)

variable (H : History c S p f a) (ht : t.1.val=1)
include H ht

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
private theorem grant_step (base : Live.Known fixed 0 s)
    (columns : Live.Known WordGuard.width 0 s) (site : s.pc=1362)
    (step : Instr.step (S.prog.env t) s u v (.alloc (.disp 37 32 312) (.reg 1169)) =
      some (r,z)) : Announced t r := by
  have dest : s.val (S.prog.env t) (.disp 37 32 312) = some 1336 :=
    base.knows.opd (Tile.text H ht) (by rw [site]; rfl)
  have dim : s.val (S.prog.env t) (.reg 1169) = some 512 :=
    columns.knows.opd (Tile.text H ht) (by rw [site]; rfl)
  have mem := array H ht (off:=312) (k:=4) (n:=4) rfl rfl (by decide) (by decide)
  rw [allocate_step (device H ht) (allocator H ht) mem dest dim] at step
  obtain ⟨rest,valid,h⟩ := Option.bind_eq_some_iff.mp step
  simp only [meetStep,Instr.mask,show s.val (S.prog.env t) (.imm full) = some full from rfl,
    Option.bind_eq_bind,Option.bind_some,guard,show full % 2^32 = full from rfl,
    show full.testBit (S.prog.env t).lane = true from Prepare.allLanes _,
    ↓reduceIte,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  rw [← h.1]
  cases good : MeetOk s u.ins && ArgOk (Nat.pair 512 1336) u.ins
  · exact refused s u
  unfold grant at valid
  cases lead : (S.prog.env t).leads
  · rw [if_neg (by simp [lead])] at valid
    cases valid
    intro k j b hit x o mem
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hit
    have use : Ev.acc b ∈ st := List.mem_of_getElem? hj
    have stage := List.mem_of_getElem? hs
    simp [lead,syncEvs,meetEv] at stage
    rcases stage with rfl|rfl|rfl <;> simp [meetEv] at use <;>
      subst b <;> simp [Corr.Fix.Output.atByte,History.meet] at mem
  rw [if_pos lead] at valid
  obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp valid
  obtain ⟨cs,span,events⟩ := Option.bind_eq_some_iff.mp go
  cases events
  have tile (x o : Nat) : byte x o ∉ cs := by
    intro h
    obtain ⟨_,_,loc⟩ := mapM_mem span _ h
    exact tensor_outside (keep:=fun _ => false) loc x o rfl rfl
  simp only [good,lead,syncEvs,List.cons_append,List.nil_append,↓reduceIte,Option.isSome_some]
  intro k j b hit x o mem
  rcases k with _|_|_|_|_|_|_|k <;> rcases j with _|_|j <;> cases hit
  all_goals first
    | exact ⟨rfl,rfl,v.num 0,u.own 2,rfl,rfl⟩
    | exact (tile x o mem).elim
    | simp [Corr.Fix.Output.atByte,History.meet] at mem

set_option maxRecDepth 8192 in
private theorem grant_valid (base : Live.Known fixed 0 s)
    (columns : Live.Known WordGuard.width 0 s) (site : s.pc=1362)
    (hv : Valid (S.prog.env t) s r z) : Announced t r := by
  obtain ⟨_,code,_⟩ := decoded_step H ht (.inl hv)
  rw [site] at code
  have line : (S.prog.env t).code[s.pc]? = some (none,
      .alloc (.disp 37 32 312) (.reg 1169)) := by rw [site]; exact code
  obtain ⟨_,_,go⟩ := took line rfl hv
  exact grant_step H ht base columns site go

theorem announced (base : Live.Known fixed 0 s)
    (columns : Live.Known WordGuard.width 0 s) (site : s.pc=1362)
    (step : Next (S.prog.env t) s r z) : Announced t r := by
  rcases step with good|bad
  · exact grant_valid H ht base columns site good
  cases bad with
  | error =>
    apply Announced.fail
    intro k j b hit
    simp at hit
  | @unset _ _ _ _ full _ _ _ fill hv _ =>
    exact Announced.fail (grant_valid H ht (s:={s with regs:=full})
      (fun d hd on_ => fill _ _ (base d hd on_))
      (fun d hd on_ => fill _ _ (columns d hd on_)) site hv)

end Lachesis.FA4SplitContext.Tile.Input.Bottom
#print axioms Lachesis.FA4SplitContext.Tile.Input.Bottom.announced
