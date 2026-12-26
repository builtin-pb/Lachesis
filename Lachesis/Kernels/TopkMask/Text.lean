import Tools.Decode.Command

/-! # The cu130 provider entry with the exit acquire -/

namespace Lachesis.TopkMask

def text : String := include_str "kernel.ptx"

decode_kernel text dependent

end Lachesis.TopkMask
