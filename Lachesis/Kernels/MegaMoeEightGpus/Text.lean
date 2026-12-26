import Tools.Decode.Command

/-! # The two texts, and what they decode to -/

namespace Lachesis.MegaMoeEightGpus

/-- The kernel, and the stand-in for what writes a rank's tokens. -/
def text : String := include_str "kernel.ptx"
def writerText : String := include_str "writer.ptx"

decode_kernel writerText dependent
decode_kernel text dependent

end Lachesis.MegaMoeEightGpus
#print axioms Lachesis.MegaMoeEightGpus.text.decoded
