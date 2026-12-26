import Tools.Decode.Command

/-! # TransformerEngine's BF16 to E4M3 cast for the B300 -/

namespace Lachesis.Cast

def text : String := include_str "kernel.ptx"

decode_kernel text

end Lachesis.Cast
