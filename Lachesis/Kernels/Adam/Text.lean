import Tools.Decode.Command

/-! # FusedAdam's text, and what it decodes to -/

namespace Lachesis.Adam

def text : String := include_str "kernel.ptx"

decode_kernel text

end Lachesis.Adam
