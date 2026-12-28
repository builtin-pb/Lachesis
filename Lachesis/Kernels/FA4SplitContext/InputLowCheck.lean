import Kernels.FA4SplitContext.InputLowUnits

/-! # Checking shared accesses before and after failure -/
namespace Lachesis.FA4SplitContext.Tile.Input.Bottom
open Front Flow
open Corr.Fix.Overlay (separated_at)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick} {op : Instr Reg}
  (H : History c S p f a) (ht : t.1.val=1)
include H ht

set_option maxHeartbeats 3000000 in
theorem check_step (regs : Addresses s) (good : Low.classified s.pc op)
    (safe : check s.pc op)
    (step : Instr.step (S.prog.env t) s u v op = some (r,z)) : Apart s.pc r := by
  unfold Low.classified at good
  rcases Bool.or_eq_true_iff.mp good with plain|good
  · exact .only (independent_step keep H ht plain step)
  split at good
  · obtain ⟨_,val,ok⟩ := separated_at H ht regs (test:=whole) safe
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fp,hf,_,_,_,_,rfl,_⟩ := step
    refine .only ⟨?_,by simp⟩
    intro st hs b hb
    obtain rfl := List.mem_singleton.mp hs
    cases List.mem_singleton.mp hb
    exact away_bytes H ht (.inl rfl) hf ok
  · obtain ⟨_,val,ok⟩ := separated_at H ht regs (test:=whole) safe
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fp,hf,_,_,_,_,_,_,_,_,rfl,_⟩ := step
    refine .only ⟨?_,by simp⟩
    intro st hs b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl <;> cases List.mem_singleton.mp hb <;>
      exact away_bytes H ht (.inl rfl) hf ok
  · obtain ⟨_,val,ok⟩ := separated_at H ht regs (test:=whole) safe
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fp,hf,_,_,_,_,_,_,rfl,_⟩ := step
    refine .only ⟨?_,by simp⟩
    intro st hs b hb
    obtain rfl := List.mem_singleton.mp hs
    cases List.mem_singleton.mp hb
    exact away_bytes H ht (.inl rfl) hf ok
  · obtain ⟨_,val,ok⟩ := separated_at H ht regs (test:=whole) safe
    exact .only (commit H ht val ok step)
  · rcases Bool.or_eq_true_iff.mp safe with site|out
    · simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_some,
        Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
      obtain ⟨_,_,_,_,rfl,_⟩ := step
      exact ⟨.inr (.inl (Nat.beq_eq.mp site)),by simp⟩
    obtain ⟨_,val,lo⟩ := highAddress H ht regs out
    simp only [Instr.step,loadStep,val,Option.bind_some,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fps,hf,rfl,_⟩ := step
    refine .only ⟨?_,by simp⟩
    intro st hs b hb
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨⟨fp,i⟩,hi,hb⟩ := List.mem_map.mp hb
    cases hb
    exact away_elems H ht hf lo (List.fst_mem_of_mem_zipIdx hi)
  · obtain ⟨_,val,lo⟩ := highAddress H ht regs safe
    simp only [Instr.step,val,Option.bind_some,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fps,hf,_,_,rfl,_⟩ := step
    refine .only ⟨?_,by simp⟩
    intro st hs b hb
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨⟨fp,i⟩,hi,hb⟩ := List.mem_map.mp hb
    cases hb
    exact away_elems H ht hf lo (List.of_mem_zip hi).1
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,q⟩ := step
    exact ⟨.inl (Nat.beq_eq.mp safe),by simp [tcStep_unit q]⟩
  · exact mma_apart H ht step
  · rename_i dst src bs mb _
    obtain ⟨_,val,ok⟩ := separated_at H ht regs (test:=whole) safe
    rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).2 with base|ring
    · cases arg : fixedAt s.pc dst with
      | none => rw [arg] at base; contradiction
      | some n =>
        rw [arg] at base
        exact .only (bulk H ht (fixed_at H ht regs arg) val (Nat.ble_eq.mp base) ok step)
    obtain ⟨_,dest,lo⟩ := ring_at H ht regs ring
    exact .only (bulk H ht dest val (Nat.ble_eq.mp lo) ok step)
  contradiction

theorem test : Criterion H t Apart := by
  refine ⟨fun _ => .only ⟨by simp,by simp⟩,fun h => h.fail,?_⟩
  intro s z r u v op small regs cohort hline h
  have good := List.all_eq_true.mp Low.all_sites _ (List.mem_range.mpr small)
  have safe := List.all_eq_true.mp checked _ (List.mem_range.mpr small)
  rw [← hline] at good safe
  exact check_step H ht regs good safe h

end Lachesis.FA4SplitContext.Tile.Input.Bottom
#print axioms Lachesis.FA4SplitContext.Tile.Input.Bottom.test
