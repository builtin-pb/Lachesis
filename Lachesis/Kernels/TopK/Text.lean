import Tools.Decode.Command

/-! # The kernel's text, and what it decodes to -/

namespace Lachesis.TopK

def text : String := include_str "kernel.ptx"

decode_kernel text

end Lachesis.TopK
