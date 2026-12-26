import Kernels.GemmFp4.Propose

/-! # The legs of the MMA warps -/
namespace Lachesis.GemmFp4.Legs
open Front Static
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

noncomputable def outs_r0w4e : Outs := by_elab return (← propose ⟨0,4,true⟩).1
noncomputable def r0w4e : Legs := by_elab return (← propose ⟨0,4,true⟩).2
theorem derive_r0w4e : derive (text.program.body[·]?) ⟨0,4,true⟩ outs_r0w4e = some r0w4e := by by_reduction

noncomputable def outs_r0w4o : Outs := by_elab return (← propose ⟨0,4,false⟩).1
noncomputable def r0w4o : Legs := by_elab return (← propose ⟨0,4,false⟩).2
theorem derive_r0w4o : derive (text.program.body[·]?) ⟨0,4,false⟩ outs_r0w4o = some r0w4o := by by_reduction

noncomputable def outs_r1w4e : Outs := by_elab return (← propose ⟨1,4,true⟩).1
noncomputable def r1w4e : Legs := by_elab return (← propose ⟨1,4,true⟩).2
theorem derive_r1w4e : derive (text.program.body[·]?) ⟨1,4,true⟩ outs_r1w4e = some r1w4e := by by_reduction

noncomputable def outs_r1w4o : Outs := by_elab return (← propose ⟨1,4,false⟩).1
noncomputable def r1w4o : Legs := by_elab return (← propose ⟨1,4,false⟩).2
theorem derive_r1w4o : derive (text.program.body[·]?) ⟨1,4,false⟩ outs_r1w4o = some r1w4o := by by_reduction

end Lachesis.GemmFp4.Legs
