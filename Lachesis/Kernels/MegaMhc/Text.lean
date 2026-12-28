import Tools.Decode.Command

/-! # The edited text, and what it decodes to -/

namespace Lachesis.MegaMhc

def text : String := include_str "kernel.ptx"

decode_kernel text dependent

end Lachesis.MegaMhc
