import Kernels.FA4Backward.Accounting

/-! # Two arithmetic witnesses from algorithm.md

These check the indicated word calculations, independently of whether both
permutations occur in an execution. -/

namespace Lachesis.Backward
open FA4Causal (tcKey)
open Numerics (dot blackwell operand_length)

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-- Four bfloat16 products in the first group give 2^127. The zero groups
leave it unchanged. Combining two packs in dV gives infinity. -/
theorem overflow :
    dot tcKey blackwell [] []
      ⟨(List.range 16).map (fun _ => 0x3f80),operand_length⟩
      ⟨(List.range 16).map (fun i => if i < 4 then 0x7e00 else 0),operand_length⟩ 0 = some 0x7f000000 ∧
    dot tcKey blackwell [] []
      ⟨(List.range 16).map (fun _ => 0),operand_length⟩
      ⟨(List.range 16).map (fun _ => 0),operand_length⟩ 0x7f000000 = some 0x7f000000 ∧
    reduce (fun _ => 0x7f000000) [0,1] = 0x7f800000 := by
  decide +kernel

/-- The two orders of the same four dQ parts can disagree even in bf16. -/
theorem cancellation :
    let w : Nat → Nat := fun i => [0x3a800000,0xba800000,0x2e000000,0][i]?.getD 0
    reduce w [0,1,2,3] = 0x2e000000 ∧ reduce w [0,2,1,3] = 0 ∧
    Converts .q 0x2e000000 0x2c35 ∧ Converts .q 0 0 := by
  refine ⟨?_, ?_, ⟨0x2c3504f3, ?_, ?_⟩, ⟨0, ?_, ?_⟩⟩ <;> decide +kernel

end Lachesis.Backward

#print axioms Lachesis.Backward.overflow
#print axioms Lachesis.Backward.cancellation
