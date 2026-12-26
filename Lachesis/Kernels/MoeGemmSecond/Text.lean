import Tools.Decode.Command

/-! # The product's text, and what it decodes to -/

namespace Lachesis.MoeGemmSecond

def text : String := include_str "kernel.ptx"

decode_kernel text

end Lachesis.MoeGemmSecond
