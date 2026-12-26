import Tools.Decode.Command

/-! # The kernel's text, and what the front end decodes it to: `text.program`, whose line `i` is `text.line i` -/

namespace Lachesis.GemmListener

def text : String := include_str "kernel.ptx"
decode_kernel text

end Lachesis.GemmListener
