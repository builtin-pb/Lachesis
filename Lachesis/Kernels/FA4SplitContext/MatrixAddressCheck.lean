import Kernels.FA4SplitContext.MatrixAddressRegs

/-! # Every operand in a load interval is a live tensor address

The decoded instruction selects a register. Every register on this
list leaves space for at least the widest access of 32 columns. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow
open Dispatch (Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record}

namespace Address
set_option maxRecDepth 65536

def available (pc n : Nat) : Src Reg → Bool
  | .reg k => Nat.ble n 32 && outputs.any (fun d => Nat.beq k d.reg && d.on pc)
  | _ => false

def check (pc : Nat) : Flow.Line → Bool
  | (none,.tcLd .s32x32b false ds d 0 0) => available pc ds.length d
  | (none,.tcSt .s32x32b false d 0 0 xs) => available pc xs.length d
  | _ => true

set_option maxHeartbeats 5500000 in
theorem checked : (List.range 5309).all (fun pc => !running pc || check pc (lineAt pc)) =
    true := by decide +kernel

set_option maxHeartbeats 3500000 in
theorem columns {d : Live} {w : Nat} (hd : d ∈ outputs) (hw : w < 16) :
    ∃ a, a + 32 ≤ 512 ∧ d.value w = high w + a := by
  have all : (List.range 16).all (fun w => outputs.all (fun d =>
      let a := d.value w - high w
      Nat.ble (a + 32) 512 && Nat.beq (d.value w) (high w + a))) = true := by decide +kernel
  have ok := List.all_eq_true.mp (List.all_eq_true.mp all _ (List.mem_range.mpr hw)) _ hd
  exact ⟨d.value w - high w,Nat.ble_eq.mp (Bool.and_eq_true_iff.mp ok).1,
    Nat.beq_eq.mp (Bool.and_eq_true_iff.mp ok).2⟩

end Address
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Address.checked
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Address.columns
