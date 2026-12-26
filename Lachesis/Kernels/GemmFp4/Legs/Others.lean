import Kernels.GemmFp4.Propose

/-! # The legs of the other epilogue warps -/
namespace Lachesis.GemmFp4.Legs
open Front Static
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

noncomputable def outs_r0w1e : Outs := by_elab return (← propose ⟨0,1,true⟩).1
noncomputable def r0w1e : Legs := by_elab return (← propose ⟨0,1,true⟩).2
theorem derive_r0w1e : derive (text.program.body[·]?) ⟨0,1,true⟩ outs_r0w1e = some r0w1e := by by_reduction

noncomputable def outs_r0w1o : Outs := by_elab return (← propose ⟨0,1,false⟩).1
noncomputable def r0w1o : Legs := by_elab return (← propose ⟨0,1,false⟩).2
theorem derive_r0w1o : derive (text.program.body[·]?) ⟨0,1,false⟩ outs_r0w1o = some r0w1o := by by_reduction

noncomputable def outs_r1w1e : Outs := by_elab return (← propose ⟨1,1,true⟩).1
noncomputable def r1w1e : Legs := by_elab return (← propose ⟨1,1,true⟩).2
theorem derive_r1w1e : derive (text.program.body[·]?) ⟨1,1,true⟩ outs_r1w1e = some r1w1e := by by_reduction

noncomputable def outs_r1w1o : Outs := by_elab return (← propose ⟨1,1,false⟩).1
noncomputable def r1w1o : Legs := by_elab return (← propose ⟨1,1,false⟩).2
theorem derive_r1w1o : derive (text.program.body[·]?) ⟨1,1,false⟩ outs_r1w1o = some r1w1o := by by_reduction

end Lachesis.GemmFp4.Legs
