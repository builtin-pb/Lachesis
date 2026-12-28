import Kernels.FA4SplitContext.CorrLowForm
import Kernels.FA4SplitContext.SoftSitesLow
import Kernels.FA4SplitContext.FVerified

/-! # Reads in the first 272 shared bytes -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay
open Front Flow Tile
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {v : Pick} {u : Told} {op : Instr Reg}
  (H : History c S p f a) (ht : t.1.val=1)
include H ht

set_option maxHeartbeats 3000000 in
theorem guard_step (regs : Addresses s) (good : Low.classified s.pc op)
    (safe : examine s.pc op)
    (step : Instr.step (S.prog.env t) s u v op = some (r,z)) : Guarded s.pc r := by
  unfold Low.classified at good
  rcases Bool.or_eq_true_iff.mp good with plain|good
  · exact .only (independent_step Low.keep H ht plain step)
  split at good
  · obtain ⟨_,val,_⟩ := Low.target_valid H ht regs good
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fp,hf,n,hn,b,hb,rfl,_⟩ := step
    refine ⟨?_,.inr (by simp)⟩
    intro st hs b he
    obtain rfl := List.mem_singleton.mp hs
    cases List.mem_singleton.mp he
    intro _ _ _ _ rd; cases rd
  · obtain ⟨_,val,_⟩ := Low.target_valid H ht regs good
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fp,hf,_,_,_,_,_,_,_,_,rfl,_⟩ := step
    refine ⟨?_,.inr (by simp)⟩
    intro st hs b he
    rcases List.mem_cons.mp hs with rfl|hs
    · cases List.mem_singleton.mp he
      intro _ _ _ _ _; exact ⟨rfl,fun h => by cases h⟩
    obtain rfl := List.mem_singleton.mp hs
    cases List.mem_singleton.mp he
    intro _ _ _ _ _; exact ⟨rfl,fun h => by cases h⟩
  · obtain ⟨_,val,sep⟩ := separated_at H ht regs (test:=other) safe
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fp,hf,n,hn,b,hb,m,hm,rfl,_⟩ := step
    refine ⟨?_,.inr (by simp)⟩
    intro st hs b he
    obtain rfl := List.mem_singleton.mp hs
    cases List.mem_singleton.mp he
    intro _ _ _ hit _; exact ⟨rfl,fun _ => side H ht hf sep hit⟩
  · obtain ⟨valid,_⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨_,val,_⟩ := Low.target_valid H ht regs valid
    simp only [Instr.step,val,Option.mapM_none,Env.dests,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,us,hu,rfl,_⟩ := step
    refine ⟨?_,.inl (Nat.beq_eq.mp safe)⟩
    intro st hs b he
    obtain rfl := List.mem_singleton.mp hs
    simp at he
  · obtain ⟨_,val,lo⟩ := Low.above_valid H ht regs safe
    simp only [Instr.step,loadStep,val,Option.bind_some,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fps,hf,rfl,_⟩ := step
    refine ⟨?_,.inr (by simp)⟩
    intro st hs b hb
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨⟨fp,i⟩,hi,hb⟩ := List.mem_map.mp hb
    cases hb
    exact .high (Low.away_elems H ht hf lo (List.fst_mem_of_mem_zipIdx hi))
  · obtain ⟨_,val,lo⟩ := Low.above_valid H ht regs good
    simp only [Instr.step,val,Option.bind_some,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fps,hf,_,_,rfl,_⟩ := step
    refine ⟨?_,.inr (by simp)⟩
    intro st hs b hb
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨⟨fp,i⟩,hi,hb⟩ := List.mem_map.mp hb
    cases hb
    exact .high (Low.away_elems H ht hf lo (List.of_mem_zip hi).1)
  · obtain ⟨_,val,lo⟩ := Low.above_valid H ht regs good
    exact .only (restrict_alloc H ht val (fun a h _ => Nat.ble_eq.mpr (by omega)) step)
  · have sides : (S.prog.env t).sides = some [.own] := by
      unfold Env.sides
      rw [(plain H ht).1]
    simp only [Instr.step,sides,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨x,hx,ss,rfl,_,ho,_,_,us,hu,rfl,_⟩ := step
    refine ⟨?_,.inl (Nat.beq_eq.mp safe)⟩
    intro st hs b he
    obtain rfl := List.mem_singleton.mp hs
    simp at he
  · obtain ⟨_,val,sep⟩ := separated_at H ht regs (test:=other) safe
    exact bulk H ht val sep step
  contradiction

theorem guard_criterion : Criterion H t Guarded := by
  refine ⟨fun _ => .nil,fun h => h.failed,?_⟩
  intro s z r u v op small regs cohort hline h
  have good := List.all_eq_true.mp Low.all_sites _ (List.mem_range.mpr small)
  have safe := List.all_eq_true.mp tested _ (List.mem_range.mpr small)
  rw [← hline] at good safe
  exact guard_step H ht regs good safe h

end Lachesis.FA4SplitContext.Corr.Fix.Overlay
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.guard_criterion
