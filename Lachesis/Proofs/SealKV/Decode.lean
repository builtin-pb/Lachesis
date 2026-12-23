import Front.Prog

/-! The B300 narrow merge entry extracted from the SealKV k4v4 module. -/

namespace Lachesis.SealKV

open Front

def text : String := include_str "../../../kernels/sealkv-reduce.ptx"

/-- The recorded entry decodes, with every float operation marked. -/
theorem decodes : (decodeKernelText text).toOption.map (·.warned.unfused) = some 0 := by
  native_decide

#print axioms decodes

end Lachesis.SealKV
