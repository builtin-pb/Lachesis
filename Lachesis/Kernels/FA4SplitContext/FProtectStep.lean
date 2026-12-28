import Kernels.FA4SplitContext.FProtectUnits

/-! # The forward instruction check implies the data-writer classification -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick} {op : Instr Reg}
  (H : History c S p f a) (ht : t.1.val = 1) (regs : Addresses s)

include H ht regs
set_option maxHeartbeats 2000000 in
theorem protect_step (good : dataSite s.pc op)
    (step : Instr.step (S.prog.env t) s u v op = some (r,z)) : Protected r := by
  unfold dataSite at good
  rcases Bool.or_eq_true_iff.mp good with plain|good
  · exact (independent_step ctrls H ht plain step).protected
  split at good
  · obtain ⟨_,val,out⟩ := control_at H ht regs good
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fp,hf,n,hn,b,hb,rfl,_⟩ := step
    refine ⟨?_,by simp⟩
    intro st hs b hb _
    obtain rfl := List.mem_singleton.mp hs
    cases List.mem_singleton.mp hb
    exact .inl (ctrl_bytes H ht (.inl rfl) hf out)
  · obtain ⟨_,val,out⟩ := control_at H ht regs good
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fp,hf,n,hn,b,hb,m,hm,rfl,_⟩ := step
    refine ⟨?_,by simp⟩
    intro st hs b hb _
    obtain rfl := List.mem_singleton.mp hs
    cases List.mem_singleton.mp hb
    exact .inl (ctrl_bytes H ht (.inl rfl) hf out)
  · obtain ⟨_,val,out⟩ := control_at H ht regs good
    exact protect_commit H ht val out step
  · simp only [Instr.step,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,fp,hf,_,_,_,_,_,_,_,_,rfl,_⟩ := step
    refine ⟨?_,by simp⟩
    intro st hs b hb wr
    rcases List.mem_cons.mp hs with rfl|hs
    · cases List.mem_singleton.mp hb; cases wr
    obtain rfl := List.mem_singleton.mp hs
    cases List.mem_singleton.mp hb; cases wr
  · simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,fps,hf,rfl,_⟩ := step
    refine ⟨?_,by simp⟩
    intro st hs b hb wr
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨⟨fp,i⟩,hi,hb⟩ := List.mem_map.mp hb
    cases hb; cases wr
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,fps,hf,_,_,rfl,_⟩ := step
    refine ⟨?_,by simp⟩
    intro st hs b hb wr
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨⟨fp,i⟩,hi,hb⟩ := List.mem_map.mp hb
    cases hb
    exact .inr ⟨_,_,rfl⟩
  · obtain ⟨_,val,out⟩ := control_at H ht regs good
    exact (restrict_alloc H ht val (control_bytes out) step).protected
  · exact protect_mma H ht step
  · obtain ⟨_,val,out⟩ := control_at H ht regs good
    exact protect_bulk H ht val out step
  contradiction

end Lachesis.FA4SplitContext.Tile
#print axioms Lachesis.FA4SplitContext.Tile.protect_step
