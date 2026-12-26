import Tools.Decode.Command

/-! # The sampling kernel's text, and what it decodes to -/

namespace Lachesis.Sampler

def text : String := include_str "kernel.ptx"

decode_kernel text

end Lachesis.Sampler
