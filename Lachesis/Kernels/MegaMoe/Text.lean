import Tools.Decode.Command

/-! # The kernel's text, and what it decodes to -/

namespace Lachesis.MegaMoe

def text : String := include_str "kernel.ptx"

decode_kernel text

end Lachesis.MegaMoe
