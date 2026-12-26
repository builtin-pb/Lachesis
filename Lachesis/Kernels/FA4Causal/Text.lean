import Tools.Decode.Command

/-! # The kernel's text, and what it decodes to -/

namespace Lachesis.FA4Causal

def text : String := include_str "kernel.ptx"

decode_kernel text

end Lachesis.FA4Causal
