import Tools.Decode.Command

/-! # The two texts, and what they decode to -/

namespace Lachesis.AllReduceSglOneFence

/-- The kernel that adds, and the one that copies into the workspace and out of it. -/
def text : String := include_str "kernel.ptx"
def copyText : String := include_str "copy.ptx"

decode_kernel copyText dependent
decode_kernel text dependent

end Lachesis.AllReduceSglOneFence
#print axioms Lachesis.AllReduceSglOneFence.text.decoded
