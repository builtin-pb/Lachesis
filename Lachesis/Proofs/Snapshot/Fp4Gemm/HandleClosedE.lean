import Proofs.Snapshot.Fp4Gemm.HandleClosed

/-! # The epilogue's tables are closed and its stores beside the word -/
namespace Lachesis.Fp4

theorem epilogue_sure : ([⟨0,0,true⟩,⟨0,1,true⟩,⟨1,0,true⟩,⟨1,1,true⟩].all Role.sure) = true := by by_computation

end Lachesis.Fp4
