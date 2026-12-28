import Kernels.FA4SplitContext.InputMailProtectUnits

/-! # Records at the end of the mailbox
Control instructions are confined to the two barrier arrays. Ordinary
loads and stores use the per-instruction bounds for lane addresses. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Padding
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick} {op : Instr Reg}
  (H : History c S p f a) (ht : t.1.val=1)
include H ht

set_option maxHeartbeats 2300000 in
private theorem harmless (regs : Addresses s) (good : dataSite s.pc op)
    (cls : classified s.pc op) (test : safe s.pc op)
    (step : Instr.step (S.prog.env t) s u v op = some (r,z)) : Clear r := by
  unfold dataSite at good
  rcases Bool.or_eq_true_iff.mp good with plain|good
  · exact .only (independent_step ctrls H ht plain step)
  split at good
  · obtain ⟨_,val,out⟩ := control_at H ht regs good
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fp,hf,_,_,_,_,rfl,_⟩ := step
    refine ⟨?_,by simp⟩
    intro st hs b hb
    obtain rfl := List.mem_singleton.mp hs
    cases List.mem_singleton.mp hb
    exact miss (ctrl_bytes H ht (.inl rfl) hf out)
  · obtain ⟨_,val,out⟩ := control_at H ht regs good
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fp,hf,_,_,_,_,_,_,rfl,_⟩ := step
    refine ⟨?_,by simp⟩
    intro st hs b hb
    obtain rfl := List.mem_singleton.mp hs
    cases List.mem_singleton.mp hb
    exact miss (ctrl_bytes H ht (.inl rfl) hf out)
  · obtain ⟨_,val,out⟩ := control_at H ht regs good
    simp only [Instr.step,val,Option.mapM_none,Env.dests,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,us,hu,rfl,_⟩ := step
    constructor
    · intro st hs b hb
      obtain rfl := List.mem_singleton.mp hs
      simp at hb
    intro bs hbs b hb _
    obtain ⟨d,hd,read⟩ := mapM_mem hu _ hbs
    obtain rfl := List.mem_singleton.mp hd
    simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at read
    obtain ⟨fp,hf,rfl⟩ := read
    obtain rfl := List.mem_singleton.mp hb
    exact miss (ctrl_bytes H ht (.inr rfl) hf out)
  · obtain ⟨_,val,out⟩ := control_at H ht regs test
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fp,hf,_,_,_,_,_,_,_,_,rfl,_⟩ := step
    refine ⟨?_,by simp⟩
    intro st hs b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl <;> cases List.mem_singleton.mp hb <;>
      exact miss (ctrl_bytes H ht (.inl rfl) hf out)
  · obtain ⟨_,val,out⟩ := address H ht regs test
    simp only [Instr.step,loadStep,val,Option.bind_some,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fps,hf,rfl,_⟩ := step
    refine ⟨?_,by simp⟩
    intro st hs b hb
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨⟨fp,i⟩,hi,hb⟩ := List.mem_map.mp hb
    cases hb
    exact fun {_ _} => disjoint H ht hf out (List.fst_mem_of_mem_zipIdx hi)
  · obtain ⟨_,val,out⟩ := address H ht regs test
    simp only [Instr.step,val,Option.bind_some,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fps,hf,_,_,rfl,_⟩ := step
    refine ⟨?_,by simp⟩
    intro st hs b hb
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨⟨fp,i⟩,hi,hb⟩ := List.mem_map.mp hb
    cases hb
    exact fun {_ _} => disjoint H ht hf out (List.of_mem_zip hi).1
  · obtain ⟨_,val,out⟩ := control_at H ht regs good
    exact .only (restrict_alloc H ht val (control_bytes out) step)
  · exact matrix H ht step
  · rename_i dst src bs mb _
    obtain ⟨_,val,out⟩ := control_at H ht regs good
    simp only [classified,independent,Bool.false_or,Bool.and_eq_true] at cls
    rcases Bool.or_eq_true_iff.mp cls.2 with base|ring
    · cases eq : fixedAt s.pc dst with
      | none => rw [eq] at base; contradiction
      | some v =>
        rw [eq] at base
        exact bulk H ht (fixed_at H ht regs eq) (Nat.ble_eq.mp base) val out step
    obtain ⟨_,dest,high⟩ := ring_at H ht regs ring
    exact bulk H ht dest (Nat.ble_eq.mp high) val out step
  contradiction

theorem criterion : Criterion H t (fun _ => Clear) := by
  refine ⟨fun _ => ⟨by simp,by simp⟩,fun h => h.fail,?_⟩
  intro s z r u v op small regs _ line step
  have mem := List.mem_range.mpr small
  have good := List.all_eq_true.mp all_data _ mem
  have cls := List.all_eq_true.mp all_classified _ mem
  have test := List.all_eq_true.mp checked _ mem
  rw [← line] at good cls test
  exact harmless H ht regs good cls test step

end Lachesis.FA4SplitContext.Tile.Input.Padding
#print axioms Lachesis.FA4SplitContext.Tile.Input.Padding.criterion
