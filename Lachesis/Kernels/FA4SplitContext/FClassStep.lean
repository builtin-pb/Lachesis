import Kernels.FA4SplitContext.FClass
import Kernels.FA4SplitContext.FBarrierWord
import Kernels.FA4SplitContext.FTest
import Kernels.FA4SplitContext.FAlloc
import Kernels.FA4SplitContext.FBulk

/-! # Soundness of the forward address certificate -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow
open Dispatch (Location Record)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick} {op : Instr Reg}
  (H : History c S p f a) (ht : t.1.val = 1) (regs : Addresses s)
  (cohort : scheduler s.pc → t.2.2.val/32 = 15)

include H ht regs cohort
set_option maxHeartbeats 1700000 in
theorem class_step (good : classified s.pc op)
    (step : Instr.step (S.prog.env t) s u v op = some (r,z)) :
    Verified t s.pc r := by
  unfold classified at good
  rcases Bool.or_eq_true_iff.mp good with plain|good
  · exact (plain_step H ht plain step).ok
  split at good
  ·
    simp only [Bool.or_eq_true,Bool.and_eq_true,atFixed,decide_eq_true_eq] at good
    rcases good with (away|⟨loc,n⟩)|⟨loc,n⟩
    · obtain ⟨_,val,h⟩ := clear_at H ht regs away
      exact init_traffic H ht val (.inl h) step
    · exact init_traffic H ht (fixed_at H ht regs loc)
        (.inr (.inl ⟨rfl,fixed_at H ht regs n⟩)) step
    exact init_traffic H ht (fixed_at H ht regs loc)
      (.inr (.inr ⟨rfl,fixed_at H ht regs n⟩)) step
  ·
    simp only [Bool.or_eq_true,Bool.and_eq_true,atFixed,decide_eq_true_eq] at good
    rcases good with (away|⟨loc,pc⟩)|loc
    · obtain ⟨_,val,h⟩ := clear_at H ht regs away
      exact wait_traffic H ht val (.inl h) step
    · exact wait_traffic H ht (fixed_at H ht regs loc) (.inr (.inl ⟨rfl,pc⟩)) step
    exact wait_traffic H ht (fixed_at H ht regs loc) (.inr (.inr rfl)) step
  ·
    simp only [Bool.or_eq_true,Bool.and_eq_true,atFixed,decide_eq_true_eq] at good
    rcases good with away|⟨⟨n,zero⟩,⟨loc,w⟩|⟨loc,pc⟩⟩
    · obtain ⟨_,val,h⟩ := clear_at H ht regs away
      exact arrive_traffic H ht val (.inl rfl) (.inl h) step
    · exact arrive_traffic H ht (fixed_at H ht regs loc) (.inl rfl)
        (.inr ⟨rfl,rfl,fixed_at H ht regs n,fixed_at H ht regs zero,.inl ⟨rfl,cohort w⟩⟩) step
    exact arrive_traffic H ht (fixed_at H ht regs loc) (.inl rfl)
      (.inr ⟨rfl,rfl,fixed_at H ht regs n,fixed_at H ht regs zero,.inr ⟨rfl,pc⟩⟩) step
  ·
    simp only [Bool.or_eq_true,Bool.and_eq_true,atFixed,decide_eq_true_eq,Nat.beq_eq] at good
    rcases good with away|⟨site,k,⟨loc,n⟩|⟨loc,n⟩⟩
    · obtain ⟨_,val,h⟩ := clear_at H ht regs away
      exact shared_load H ht val (.inl h) step
    · exact shared_load H ht (fixed_at H ht regs loc) (.inr ⟨site,k,.inl ⟨rfl,n⟩⟩) step
    rcases n with n|n
    · exact shared_load H ht (fixed_at H ht regs loc) (.inr ⟨site,k,.inr (.inl ⟨rfl,n⟩)⟩) step
    exact shared_load H ht (fixed_at H ht regs loc) (.inr ⟨site,k,.inr (.inr ⟨rfl,n⟩)⟩) step
  ·
    simp only [Bool.or_eq_true,Bool.and_eq_true,atFixed,decide_eq_true_eq,Nat.beq_eq] at good
    rcases good with away|⟨⟨⟨k,loc⟩,n⟩,w⟩
    · obtain ⟨_,val,h⟩ := clear_at H ht regs away
      exact shared_store H ht val (.inl h) step
    exact shared_store H ht (fixed_at H ht regs loc) (.inr ⟨k,rfl,n,cohort w⟩) step
  ·
    obtain ⟨_,val,h⟩ := clear_at H ht regs good
    exact (commit_far H ht val h step).ok
  ·
    obtain ⟨_,val,h⟩ := clear_at H ht regs good
    exact (alloc_far H ht val h step).ok
  ·
    exact (mma_apart H ht step).ok
  · rename_i dst src bs mb _
    obtain ⟨clear,large⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨_,sig,out⟩ := clear_at H ht regs clear
    rcases Bool.or_eq_true_iff.mp large with base|ring
    · cases arg : fixedAt s.pc dst with
      | none => rw [arg] at base; contradiction
      | some n =>
        rw [arg] at base
        exact (bulk_far H ht (fixed_at H ht regs arg) sig (Nat.ble_eq.mp base) out step).ok
    obtain ⟨_,val,h⟩ := ring_at H ht regs ring
    exact (bulk_far H ht val sig (Nat.ble_eq.mp h) out step).ok
  contradiction

end Lachesis.FA4SplitContext.Tile
