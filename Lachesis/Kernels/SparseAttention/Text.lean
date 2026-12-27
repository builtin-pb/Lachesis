import Tools.Decode.Command

/-! # The compiled head64 kernel with the edits in edits.patch -/

namespace Lachesis.SparseAttention

def text : String := include_str "kernel.ptx"

decode_kernel text

end Lachesis.SparseAttention
