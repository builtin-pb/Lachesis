import Kernels.FA4SplitContext.MatrixWardMma
import Kernels.FA4SplitContext.MatrixBulk

/-! # Soundness of the write certificate -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.WordGuard
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick}
  {i k pc x addr n al : Nat} {d : Src Reg} {op : Instr Reg} {y : Ev Location}

variable (H : History c S p f a) (ht : t.1.val = 1) (regs : Addresses s)
  (dim : Live.Known width 0 s)
include H ht regs dim

set_option maxHeartbeats 1800000 in
theorem route (good : routes s.pc op)
    (step : Instr.step (S.prog.env t) s u v op = some (r,z)) :
    Covered t.2.1.val r := by
  unfold routes at good
  rcases Bool.or_eq_true_iff.mp good with plain|good
  · exact .out (independent_step keep H ht plain step)
  split at good
  · obtain ⟨_,val,h⟩ := clear_at H ht regs good
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fp,hf,_,_,_,_,rfl,_⟩ := step
    exact .single (away_bytes H ht (.inl rfl) hf h)
  · obtain ⟨_,val,h⟩ := clear_at H ht regs good
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fp,hf,_,_,_,_,_,_,rfl,_⟩ := step
    exact .single (away_bytes H ht (.inl rfl) hf h)
  · obtain ⟨_,val,h⟩ := clear_at H ht regs good
    exact .out (commit_far H ht val h step)
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := step
    refine ⟨?_,by simp⟩
    intro st hs b hb wr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl <;> cases List.mem_singleton.mp hb <;> contradiction
  · simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,rfl,_⟩ := step
    refine ⟨?_,by simp⟩
    intro st hs b hb wr
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨⟨fp,i⟩,_,hb⟩ := List.mem_map.mp hb
    cases hb
    contradiction
  · obtain ⟨_,val,h⟩ := clear_at H ht regs good
    simp only [Instr.step,val,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨fps,hf,_,_,rfl,_⟩ := step
    refine ⟨?_,by simp⟩
    intro st hs b hb _
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨⟨fp,i⟩,hi,hb⟩ := List.mem_map.mp hb
    cases hb
    exact .inl (away_elems H ht hf h (List.of_mem_zip hi).1)
  · exact alloc H ht regs dim (Nat.beq_eq.mp good) step
  · exact mma_apart H ht step
  · rename_i dst src bs mb _
    obtain ⟨clear,large⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨_,sig,out⟩ := clear_at H ht regs clear
    rcases Bool.or_eq_true_iff.mp large with base|ring
    · cases arg : fixedAt s.pc dst with
      | none => rw [arg] at base; contradiction
      | some n =>
        rw [arg] at base
        exact .out (bulk_far H ht (fixed_at H ht regs arg) sig (Nat.ble_eq.mp base) out step)
    obtain ⟨_,val,h⟩ := ring_at H ht regs ring
    exact .out (bulk_far H ht val sig (Nat.ble_eq.mp h) out step)
  contradiction

end Lachesis.FA4SplitContext.Tile.Matrix.WordGuard
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.WordGuard.route
