import Tools.Decode.Command

/-! # The routing kernel's text, and what it decodes to -/

namespace Lachesis.Llama4RoutingNext

def text : String := include_str "kernel.ptx"

decode_kernel text

end Lachesis.Llama4RoutingNext
