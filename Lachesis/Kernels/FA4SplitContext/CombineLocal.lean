import Kernels.FA4SplitContext.CombineOrigin
import Kernels.FA4SplitContext.CombineRegisters
import Kernels.FA4SplitContext.CombineReduction

/-! # Which writes can reach the transpose and the ring

For an arbitrary continuation, a shared byte is written only at a
shared store or by the destination half of a copy. All other actions
are either reads or do not name a CTA data byte.
-/

namespace Lachesis.FA4SplitContext.Combine.Shared
open Front Exec Flow
open Dispatch (Location Record)

variable {S : Launches} {t : S.Thread} {s z : State} {r : Record} {i : Instr Reg}
  {k : Nat} {c : Call} {a b d : Launched}

def addr (x n : Nat) : Location :=
  (some 2,Loc.byte "__dynamic_shmem__0" (some (x,none)) n)

def Writes (t : S.Thread) (pc : Nat) (r : Record) : Prop :=
  (∀ a, Ev.acc a ∈ r.own.flatten → a.op.writes → ∀ x j, addr x j ∈ a.fp →
    (pc = 299 ∧ a.fp = localBytes t (4*slot (producer t.2.2.val)) 4) ∨
    (pc = 304 ∧ a.fp = indexBytes t)) ∧
  ∀ a ∈ r.unit.flatten, a.op.writes → ∃ n, a.fp = stage t n ∧
    a.op = .copy 0 ∧ r.own[0]? = some [.issue .cpAsync] ∧ r.unit.length = 1

theorem Writes.failed (h : Writes t k r) : Writes t k r.fail := by
  constructor
  · simpa [StepOut.fail] using h.1
  intro a ha wr
  obtain ⟨n,hf,op,first,len⟩ := h.2 a ha wr
  refine ⟨n,hf,op,?_,len⟩
  rw [StepOut.fail]
  exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp first).1).trans first

private theorem warp {v so ord y p}
    (h : meetStep (S.prog.env t) s i v ord y p [] so = some (r,z)) :
    Writes t k r := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> split at h <;> cases h
  all_goals refine ⟨?_,by simp [StepOut.fail]⟩
  all_goals
    intro b mem
    simp [StepOut.fail,syncEvs,meetEv] at mem <;>
      cases mem <;> subst_vars <;> simp [Op.writes,addr,History.meet]

private theorem barrier {y p}
    (h : Instr.step (S.prog.env t) s y p (.bar (.imm 0) (.imm 0) .sync) = some (r,z)) :
    Writes t k r := by
  rw [Dispatch.Bar.step (S.prog.env t)] at h
  split at h
  · cases h
    refine ⟨?_,by simp [Dispatch.Bar.arrival]⟩
    intro b mem
    simp [Dispatch.Bar.arrival,syncEvs,meetEv,barEvs] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> simp [Op.writes,addr,History.meet,History.bar]
  cases h
  exact ⟨by simp [Dispatch.Bar.failed],by simp [Dispatch.Bar.failed]⟩

private theorem heap (H : History c S a b d) {y p sem w ptr vs}
    (h : Instr.step (S.prog.env t) s y p (.st sem (.sp .global) w ptr vs) = some (r,z)) :
    Writes t k r := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,_,_,elems,_,_,rfl,_⟩ := h
  refine ⟨?_,by simp⟩
  intro f mem _ x j hit
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at mem
  obtain ⟨pair,hp,hb⟩ := List.mem_map.mp mem
  cases hb
  obtain ⟨_,_,_,_,loc⟩ := Env.elems_loc elems (List.of_mem_zip hp).1 hit
  rw [History.locate] at loc
  obtain ⟨l,hl,he⟩ := Option.map_eq_some_iff.mp loc
  simp only [KLaunch.locate,Vars.locateIn,H.global_none] at hl
  obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap hl
  cases (Prod.mk.inj he).2

def light : Instr Reg → Bool
  | .ld .. | .alu .. | .bra .. | .exit | .shfl .. | .unpack .. | .vote ..
  | .asyncWait .. | .groupCommit false | .approx .. => true
  | _ => false

set_option maxHeartbeats 1500000 in
theorem simple {y p} (hi : light i)
    (h : Instr.step (S.prog.env t) s y p i = some (r,z)) : Writes t k r := by
  cases i <;> simp only [light,Bool.false_eq_true] at hi
  case ld =>
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,_,rfl,_⟩ := h
    refine ⟨?_,by simp⟩
    intro b mem
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at mem
    obtain ⟨_,_,hb⟩ := List.mem_map.mp mem
    cases hb
    simp [Op.writes]
  case shfl =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,_,_,h⟩ := h
    exact warp h
  case vote =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,h⟩ := h
    exact warp h
  case groupCommit b =>
    cases b <;> cases hi
    cases h
    exact ⟨by simp,by simp⟩
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    cases_type* Exists And
    subst_vars
    exact ⟨by simp,by simp⟩

def quiet : Instr Reg → Bool
  | .bar (.imm 0) (.imm 0) .sync | .st _ (.sp .global) _ _ _ => true
  | i => light i

theorem away (H : History c S a b d) {y p} (hi : quiet i)
    (h : Instr.step (S.prog.env t) s y p i = some (r,z)) : Writes t k r := by
  unfold quiet at hi
  split at hi
  · exact barrier h
  · exact heap H h
  exact simple hi h

end Lachesis.FA4SplitContext.Combine.Shared
