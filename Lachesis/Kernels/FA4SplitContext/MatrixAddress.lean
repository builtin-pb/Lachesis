import Kernels.FA4SplitContext.MatrixAddressLive
import Kernels.FA4SplitContext.MatrixAddressCheck

/-! # A tensor instruction in a load interval stays in the allocated columns -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s : State}

namespace Address

theorem fits (k : Address t.2.2.val s) (H : History c S p f a) (ht : t.1.val = 1)
    (b : running s.pc) {d : Src Reg} {n : Nat}
    (op : (∃ ds, lineAt s.pc = (none,.tcLd .s32x32b false ds d 0 0) ∧ n = ds.length) ∨
      (∃ xs, lineAt s.pc = (none,.tcSt .s32x32b false d 0 0 xs) ∧ n = xs.length)) :
    ∃ a, a+n ≤ 512 ∧ s.val (S.prog.env t) d = some (tensorAddr t.2.2.val a) := by
  have small : s.pc < 5309 := by
    simp only [running,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at b
    omega
  have ok := List.all_eq_true.mp checked _ (List.mem_range.mpr small)
  rw [b,Bool.not_true,Bool.false_or] at ok
  have ready : available s.pc n d := by
    rcases op with ⟨ds,line,rfl⟩|⟨xs,line,rfl⟩ <;> rw [line] at ok <;> exact ok
  cases d <;> simp only [available] at ready <;> try contradiction
  rename_i reg
  have room := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp ready).1
  obtain ⟨r,hr,active⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp ready).2
  obtain ⟨id,on_⟩ := Bool.and_eq_true_iff.mp active
  have bound := (limits H ht).2
  obtain ⟨a,fits,eq⟩ := columns hr (w:=t.2.2.val/32) (by omega)
  have elem : byThread r ∈ regs := List.mem_append_right inputs (List.mem_map_of_mem (f:=byThread) hr)
  refine ⟨a,by omega,?_⟩
  rw [Nat.beq_eq.mp id]
  exact (k _ elem on_).trans (congrArg some eq)

end Address
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Address.fits
