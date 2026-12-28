import Kernels.FA4SplitContext.CScanEntry
import Kernels.FA4SplitContext.CombineOrigin

/-! # Classification of possible writes even beyond an unexpected reply

Combining uses shared stores, copies from global to shared, meetings
and barriers. None of these can modify global memory. The only other
writes in its text are explicit global stores.
-/

namespace Lachesis.FA4SplitContext.CScan
open Front Flow Exec
open Dispatch (Location Record)

variable {S : Launches} {t : S.Thread} {s z : State} {r : Record} {i : Instr Reg}

def localLoc (S : Launches) (l : Location) : Prop :=
  S.prog.space ((ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).byte l) ≠ .global

def storeSite (i : Instr Reg) : Prop :=
  ∃ sem width ptr vs, i = .st sem (.sp .global) width ptr vs

def effects (S : Launches) (i : Instr Reg) (r : Record) : Prop :=
  (storeSite i ∨ ∀ b, Ev.acc b ∈ r.own.flatten → b.op.writes → ∀ l ∈ b.fp, localLoc S l) ∧
    ∀ b ∈ r.unit.flatten, b.op.writes → ∀ l ∈ b.fp, localLoc S l

theorem failed (h : effects S i r) : effects S i r.fail := by
  simpa [effects,StepOut.fail] using h

private theorem shared {addr : Nat} {l : Location}
    (loc : (S.prog.env t).locate (.sp .shared) 1 addr = some l) : localLoc S l := by
  rw [History.locate] at loc
  obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp loc
  have away : S.launches[t.1].d.V.spaceOf l ≠ .global := by
    simp only [KLaunch.locate,Vars.locateIn] at hl
    split at hl
    · unfold Vars.locate at hl
      obtain ⟨v,hv,hf⟩ := List.exists_of_findSome?_eq_some hl
      have hs : v.space = .shared := by simpa using (List.mem_filter.mp hv).2
      split at hf
      · cases hf
        rw [hs]
        simp [Vars.spaceOf]
      cases hf
    cases hl
  exact fun h => away ((Launches.space_byte t.1 l).symm.trans h)

private theorem meet (t : S.Thread) (mask n : Nat) :
    localLoc S ((S.prog.env t).meet mask n) := by
  rw [History.meet]
  intro h
  have e := (Launches.space_byte t.1 (.meet t.2.1.val (t.2.2.val/32) mask n)).symm.trans h
  cases e

private theorem bar (t : S.Thread) : localLoc S ((S.prog.env t).bar 0) := by
  rw [History.bar]
  intro h
  have e := (Launches.space_byte t.1 (.bar t.2.1.val 0)).symm.trans h
  cases e

private theorem warp {v so ord y p}
    (h : meetStep (S.prog.env t) s i v ord y p [] so = some (r,z)) :
    effects S i r := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> split at h <;> cases h
  all_goals refine ⟨.inr ?_,by simp [StepOut.fail]⟩
  all_goals
    intro b mem
    simp [StepOut.fail,syncEvs,meetEv] at mem <;>
      cases mem <;> subst_vars <;> simp [Op.writes,meet]

private theorem barrier {y p}
    (h : Instr.step (S.prog.env t) s y p (.bar (.imm 0) (.imm 0) .sync) = some (r,z)) :
    effects S (.bar (.imm 0) (.imm 0) .sync) r := by
  rw [Dispatch.Bar.step (S.prog.env t)] at h
  split at h
  · cases h
    refine ⟨.inr ?_,by simp [Dispatch.Bar.arrival]⟩
    intro b mem
    simp [Dispatch.Bar.arrival,syncEvs,meetEv,barEvs] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> simp [Op.writes,meet,bar]
  cases h
  exact ⟨.inr (by simp [Dispatch.Bar.failed]),by simp [Dispatch.Bar.failed]⟩

private theorem cp {a b k y p} (size : k = 4 ∨ k = 16)
    (h : Instr.step (S.prog.env t) s y p (.cpAsync a b k (.imm k)) = some (r,z)) :
    effects S (.cpAsync a b k (.imm k)) r := by
  have hi : k < 2^32 := by omega
  have hn : k ≠ 0 := by omega
  have imm : s.val (S.prog.env t) (.imm k) = some k := rfl
  simp only [Instr.step,imm,Option.bind_eq_bind,Option.bind_some,Nat.mod_eq_of_lt hi,guard,
    le_refl,↓reduceIte,hn,lt_self_iff_false,List.append_nil,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,_,_,dst,_,_,_,_,rfl,_⟩ := h
  refine ⟨.inr (by simp),?_⟩
  intro w hw writes l hl
  simp at hw
  rcases hw with rfl|rfl
  · cases writes
  · obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take hl)
    exact shared ((Env.bytes_get dst).2 j l hj)

private def light : Instr Reg → Bool
  | .ld .. | .alu .. | .bra .. | .exit | .shfl .. | .unpack .. | .vote ..
  | .asyncWait .. | .groupCommit false | .approx .. => true
  | _ => false

set_option maxHeartbeats 1500000 in
private theorem simple {y p} (hi : light i)
    (h : Instr.step (S.prog.env t) s y p i = some (r,z)) : effects S i r := by
  cases i <;> simp only [light,Bool.false_eq_true] at hi
  case ld =>
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,_,rfl,_⟩ := h
    refine ⟨.inr ?_,by simp⟩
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
    exact ⟨.inr (by simp),by simp⟩
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    cases_type* Exists And
    subst_vars
    exact ⟨.inr (by simp),by simp⟩

private def allowed : Instr Reg → Bool
  | .bar (.imm 0) (.imm 0) .sync => true
  | .cpAsync _ _ 4 (.imm 4) | .cpAsync _ _ 16 (.imm 16) => true
  | .st _ (.sp .shared) _ _ _ | .st _ (.sp .global) _ _ _ => true
  | i => light i

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1250000 in
private theorem supported :
    (combine.program.body ++ ([(none,.asyncWait .start),(none,.bra 0)] : List (Guard Reg × Instr Reg))).all
      (fun line => allowed line.2) = true := by
  decide +kernel

private theorem located {y p} (hi : allowed i)
    (h : Instr.step (S.prog.env t) s y p i = some (r,z)) : effects S i r := by
  unfold allowed at hi
  split at hi
  · exact barrier h
  · exact cp (.inl rfl) h
  · exact cp (.inr rfl) h
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,elems,_,_,rfl,_⟩ := h
    refine ⟨.inr ?_,by simp⟩
    intro b mem _ l hl
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at mem
    obtain ⟨pair,hp,hb⟩ := List.mem_map.mp mem
    cases hb
    obtain ⟨_,_,_,_,loc⟩ := Env.elems_loc elems (List.of_mem_zip hp).1 hl
    exact shared loc
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,_,_,_,rfl,_⟩ := h
    exact ⟨.inl ⟨_,_,_,_,rfl⟩,by simp⟩
  exact simple hi h

variable {c : Call} {a b d : Launched} (H : History c S a b d) (ht : t.1.val = 2)
include H ht

private theorem valid (hv : Valid (S.prog.env t) s r z) :
    ∃ g op, (S.prog.env t).code[s.pc]? = some (g,op) ∧ effects S op r := by
  unfold Valid at hv
  split at hv
  next g i line =>
    refine ⟨g,i,line,?_⟩
    rcases post_of_step hv with ⟨_,y,p,h⟩ | ⟨_,rfl,_⟩
    · rw [(code H ht).1] at line
      exact located (List.all_eq_true.mp supported (g,i) (List.mem_of_getElem? line)) h
    exact ⟨.inr (by simp),by simp⟩
  next => contradiction

theorem placement (step : Next (S.prog.env t) s r z) :
    ∃ g op, (S.prog.env t).code[s.pc]? = some (g,op) ∧ effects S op r := by
  rcases step with h|h
  · exact valid H ht h
  cases h with
  | error _ line _ => exact ⟨_,_,line,.inr (by simp [StepOut.fail]),by simp [StepOut.fail]⟩
  | unset _ _ _ hv _ =>
    obtain ⟨_,_,line,info⟩ := valid H ht hv
    exact ⟨_,_,line,failed info⟩

end Lachesis.FA4SplitContext.CScan

#print axioms Lachesis.FA4SplitContext.CScan.placement
