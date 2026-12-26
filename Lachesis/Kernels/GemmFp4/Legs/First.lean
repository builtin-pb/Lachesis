import Kernels.GemmFp4.Propose

/-! # The legs of the first epilogue warp, which also allocates, stores and frees -/
namespace Lachesis.GemmFp4.Legs
open Front Static
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

noncomputable def outs_r0w0e : Outs := by_elab return (← propose ⟨0,0,true⟩).1
noncomputable def r0w0e : Legs := by_elab return (← propose ⟨0,0,true⟩).2
theorem derive_r0w0e : derive (text.program.body[·]?) ⟨0,0,true⟩ outs_r0w0e = some r0w0e := by by_reduction

noncomputable def outs_r0w0o : Outs := by_elab return (← propose ⟨0,0,false⟩).1
noncomputable def r0w0o : Legs := by_elab return (← propose ⟨0,0,false⟩).2
theorem derive_r0w0o : derive (text.program.body[·]?) ⟨0,0,false⟩ outs_r0w0o = some r0w0o := by by_reduction

noncomputable def outs_r1w0e : Outs := by_elab return (← propose ⟨1,0,true⟩).1
noncomputable def r1w0e : Legs := by_elab return (← propose ⟨1,0,true⟩).2
theorem derive_r1w0e : derive (text.program.body[·]?) ⟨1,0,true⟩ outs_r1w0e = some r1w0e := by by_reduction

noncomputable def outs_r1w0o : Outs := by_elab return (← propose ⟨1,0,false⟩).1
noncomputable def r1w0o : Legs := by_elab return (← propose ⟨1,0,false⟩).2
theorem derive_r1w0o : derive (text.program.body[·]?) ⟨1,0,false⟩ outs_r1w0o = some r1w0o := by by_reduction

end Lachesis.GemmFp4.Legs
