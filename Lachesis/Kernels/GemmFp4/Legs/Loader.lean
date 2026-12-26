import Kernels.GemmFp4.Propose

/-! # The legs of the loader warps: each CTA, the elected lane (`e`) and the others (`o`) -/
namespace Lachesis.GemmFp4.Legs
open Front Static
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

noncomputable def outs_r0w5e : Outs := by_elab return (← propose ⟨0,5,true⟩).1
noncomputable def r0w5e : Legs := by_elab return (← propose ⟨0,5,true⟩).2
theorem derive_r0w5e : derive (text.program.body[·]?) ⟨0,5,true⟩ outs_r0w5e = some r0w5e := by by_reduction

noncomputable def outs_r0w5o : Outs := by_elab return (← propose ⟨0,5,false⟩).1
noncomputable def r0w5o : Legs := by_elab return (← propose ⟨0,5,false⟩).2
theorem derive_r0w5o : derive (text.program.body[·]?) ⟨0,5,false⟩ outs_r0w5o = some r0w5o := by by_reduction

noncomputable def outs_r1w5e : Outs := by_elab return (← propose ⟨1,5,true⟩).1
noncomputable def r1w5e : Legs := by_elab return (← propose ⟨1,5,true⟩).2
theorem derive_r1w5e : derive (text.program.body[·]?) ⟨1,5,true⟩ outs_r1w5e = some r1w5e := by by_reduction

noncomputable def outs_r1w5o : Outs := by_elab return (← propose ⟨1,5,false⟩).1
noncomputable def r1w5o : Legs := by_elab return (← propose ⟨1,5,false⟩).2
theorem derive_r1w5o : derive (text.program.body[·]?) ⟨1,5,false⟩ outs_r1w5o = some r1w5o := by by_reduction

end Lachesis.GemmFp4.Legs
