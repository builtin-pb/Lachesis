import Model.Step

namespace Lachesis.Backward
set_option maxRecDepth 4096

/-- Original PTX 1614, 1966. The first dQ MMA has D column 64, eight clear mask words
and shared A and B. The two addresses do not affect the shape check. See SURFACE row 42958–73. -/
theorem dq_accepted (a b : Nat) :
    (IDesc.of 136414352).map (fun d =>
      Mma.ok { toIDesc := d, kind := .f16, aTmem := false, d := 64, a, b,
               accumulate := false, masks := List.replicate 8 0 } 2) = some true := by
  have known : (IDesc.of 136414352).map (fun d =>
      Mma.ok { toIDesc := d, kind := .f16, aTmem := false, d := 64, a := 0, b := 0,
               accumulate := false, masks := List.replicate 8 0 } 2) = some true := by decide +kernel
  simp only [Option.map, show IDesc.of 136414352 = some ⟨1,1,1,true,true,128,128,false⟩ from rfl,
    Mma.ok, MmaKind.block, Bool.not_false, Bool.true_or, Option.isNone] at known ⊢
  exact known

/-- Changing only M to 256 still leaves a paired MN-major A outside the guard. -/
theorem wide_refused (a b : Nat) :
    (IDesc.of 0x10218490).map (fun d =>
      Mma.ok { toIDesc := d, kind := .f16, aTmem := false, d := 64, a, b,
               accumulate := false, masks := List.replicate 8 0 } 2) = some false := by
  rfl

end Lachesis.Backward
