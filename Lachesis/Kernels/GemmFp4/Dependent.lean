import Kernels.GemmFp4.Text

/-! # The same kernel as part of a stream -/
namespace Lachesis.GemmFp4
open Front

def dependentText := text
decode_kernel dependentText dependent

end Lachesis.GemmFp4
