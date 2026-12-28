import Kernels.FA4SplitContext.SoftCounts
import Kernels.FA4SplitContext.SoftSignals

/-! # Low object accesses in a decoded forward step -/
namespace Lachesis.FA4SplitContext.Tile.Low
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick} {op : Instr Reg}
  (H : History c S p f a) (ht : t.1.val = 1) (regs : Addresses s)
  (credits : Live.Known ones 0 s)

include H ht regs credits
set_option maxHeartbeats 3000000 in
theorem route (good : classified s.pc op)
    (credit : correction s.pc → unitCredit s.pc op)
    (step : Instr.step (S.prog.env t) s u v op = some (r,z)) : Route t.2.1.val s.pc r := by
  unfold classified at good
  rcases Bool.or_eq_true_iff.mp good with plain|good
  · exact .out (independent_step keep H ht plain step)
  split at good
  · obtain ⟨_,val,out⟩ := target_valid H ht regs good
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fp,hf,n,hn,b,hb,rfl,_⟩ := step
    obtain ⟨off,al,eq,_⟩ := valid_word H ht (.inl rfl) out hf
    exact Route.single al eq (.fresh _ _ rfl)
  · obtain ⟨_,val,out⟩ := target_valid H ht regs good
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fp,hf,_,_,_,_,_,_,_,_,rfl,_⟩ := step
    obtain ⟨off,al,eq,_⟩ := valid_word H ht (.inl rfl) out hf
    refine ⟨?_,by simp⟩
    intro k st hs b hb _
    have lt : k < 2 := (List.getElem?_eq_some_iff.mp hs).1
    interval_cases k <;> cases hs <;> cases List.mem_singleton.mp hb
    all_goals exact .inr ⟨_,al,eq,.query _ _ _ _ rfl,rfl⟩
  · obtain ⟨_,val,out⟩ := target_valid H ht regs good
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fp,hf,n,hn,b,hb,m,hm,rfl,_⟩ := step
    obtain ⟨off,al,eq,side⟩ := valid_word H ht (.inl rfl) out hf
    refine Route.single al eq (.arrived _ _ _ _ rfl ?_)
    rcases side with side|hit
    · exact .inl side
    have credit := credit hit
    simp only [unitCredit,Bool.and_eq_true,decide_eq_true_eq] at credit
    cases (credits.knows.opd (text H ht) credit.1).symm.trans hn
    cases (credits.knows.opd (text H ht) credit.2).symm.trans hm
    have eq : b = W15.capacity false := Option.some.inj hb.symm
    subst b
    exact .inr ⟨hit,rfl,rfl⟩
  · obtain ⟨valid,zone⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨_,val,out⟩ := target_valid H ht regs valid
    exact commit_far H ht zone val out step
  · simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,fps,hf,rfl,_⟩ := step
    refine ⟨?_,by simp⟩
    intro k st h b hb wr
    have hs := List.mem_of_getElem? h
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨⟨fp,i⟩,hi,hb⟩ := List.mem_map.mp hb
    cases hb; cases wr
  · obtain ⟨_,val,lo⟩ := above_valid H ht regs good
    simp only [Instr.step,val,Option.bind_some,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fps,hf,_,_,rfl,_⟩ := step
    refine ⟨?_,by simp⟩
    intro k st h b hb wr
    have hs := List.mem_of_getElem? h
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨⟨fp,i⟩,hi,hb⟩ := List.mem_map.mp hb
    cases hb
    exact .inl (away_elems H ht hf lo (List.of_mem_zip hi).1)
  · obtain ⟨_,val,lo⟩ := above_valid H ht regs good
    exact .out (restrict_alloc H ht val (fun a h _ => Nat.ble_eq.mpr (by omega)) step)
  · exact mma_apart H ht step
  · rename_i dst src bs mb _
    obtain ⟨clear,large⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨_,sig,out⟩ := target_valid H ht regs clear
    rcases Bool.or_eq_true_iff.mp large with base|ring
    · cases arg : fixedAt s.pc dst with
      | none => rw [arg] at base; contradiction
      | some n =>
        rw [arg] at base
        exact (bulk_far H ht (fixed_at H ht regs arg) sig (Nat.ble_eq.mp base) out step)
    obtain ⟨_,val,h⟩ := ring_at H ht regs ring
    exact (bulk_far H ht val sig (Nat.ble_eq.mp h) out step)
  contradiction

end Lachesis.FA4SplitContext.Tile.Low
#print axioms Lachesis.FA4SplitContext.Tile.Low.route
