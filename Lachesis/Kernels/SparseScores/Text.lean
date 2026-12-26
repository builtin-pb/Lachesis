import Tools.Decode.Command

/-! # The kernel's text, and what it decodes to -/

namespace Lachesis.SparseScores

/-- The kernel's text, as the host compiles it, with the edits that `host.md` lists. -/
def text : String := include_str "kernel.ptx"

decode_kernel text

end Lachesis.SparseScores
