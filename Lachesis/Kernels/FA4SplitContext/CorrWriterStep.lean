import Kernels.FA4SplitContext.CorrWriterUnits

/-! # The forward instruction check implies the data-writer classification -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Output
open Front Flow Tile
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick} {op : Instr Reg}
  (H : History c S p f a) (ht : t.1.val = 1) (regs : Addresses s)

include H ht regs
set_option maxHeartbeats 2000000 in
theorem protect_step (good : dataSite s.pc op) (all : classified s.pc op)
    (sites : inspectSite s.pc op)
    (step : Instr.step (S.prog.env t) s u v op = some (r,z)) : Writers t s.pc r := by
  unfold dataSite at good
  rcases Bool.or_eq_true_iff.mp good with plain|good
  · exact .only (independent_step ctrls H ht plain step)
  split at good
  · obtain ⟨_,val,out⟩ := control_at H ht regs good
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fp,hf,n,hn,b,hb,rfl,_⟩ := step
    refine ⟨?_,by simp⟩
    intro st hs b hb _
    obtain rfl := List.mem_singleton.mp hs
    cases List.mem_singleton.mp hb
    intro x j yes hit
    exact (outside yes (ctrl_bytes H ht (.inl rfl) hf out _ hit)).elim
  · obtain ⟨_,val,out⟩ := control_at H ht regs good
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fp,hf,n,hn,b,hb,m,hm,rfl,_⟩ := step
    refine ⟨?_,by simp⟩
    intro st hs b hb _
    obtain rfl := List.mem_singleton.mp hs
    cases List.mem_singleton.mp hb
    intro x j yes hit
    exact (outside yes (ctrl_bytes H ht (.inl rfl) hf out _ hit)).elim
  · obtain ⟨_,val,out⟩ := control_at H ht regs good
    simp only [Instr.step,val,Option.mapM_none,Env.dests,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,us,hu,rfl,_⟩ := step
    refine ⟨?_,?_⟩
    · intro st hs b hb
      obtain rfl := List.mem_singleton.mp hs
      simp at hb
    intro bs hbs b hb _ x j yes hit
    obtain ⟨d,hd,read⟩ := mapM_mem hu _ hbs
    obtain rfl := List.mem_singleton.mp hd
    simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at read
    obtain ⟨fp,hf,rfl⟩ := read
    obtain rfl := List.mem_singleton.mp hb
    exact (outside yes (ctrl_bytes H ht (.inr rfl) hf out _ hit)).elim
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
  · obtain ⟨_,val,out⟩ := address H ht regs sites
    exact store H ht val out step
  · obtain ⟨_,val,out⟩ := control_at H ht regs good
    exact .only (restrict_alloc H ht val (control_bytes out) step)
  · exact matrix H ht step
  · rename_i dst src bs mb heq
    obtain ⟨_,val,out⟩ := control_at H ht regs good
    have cls : (fixedAt s.pc dst).any (Nat.ble 3456) ||
        (List.range 16).all (fun x => (ringAt s.pc x dst).any (Nat.ble 3456)) := by
      simp only [classified,independent,Bool.false_or,Bool.and_eq_true] at all
      exact all.2
    rcases Bool.or_eq_true_iff.mp cls with base|ring
    · cases eq : fixedAt s.pc dst with
      | none => rw [eq] at base; contradiction
      | some v =>
        rw [eq] at base
        exact bulk H ht (fixed_at H ht regs eq) (Nat.ble_eq.mp base) val out step
    obtain ⟨_,loc,high⟩ := ring_at H ht regs ring
    exact bulk H ht loc (Nat.ble_eq.mp high) val out step
  contradiction

omit regs in
theorem check :
    Criterion H t (Writers t) := by
  refine ⟨fun _ => .empty,fun h => h.fail,?_⟩
  intro s z r u v op small regs _ hline h
  have mem := List.mem_range.mpr small
  have good := List.all_eq_true.mp all_data _ mem
  have cls := List.all_eq_true.mp all_classified _ mem
  have site := List.all_eq_true.mp stores _ mem
  rw [← hline] at good cls site
  exact protect_step H ht regs good cls site h

end Lachesis.FA4SplitContext.Corr.Fix.Output

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Output.check
