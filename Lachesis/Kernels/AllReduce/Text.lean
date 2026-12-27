import Tools.Decode.Command

/-! # Edited FlashInfer kernels for the two launches on each rank -/

namespace Lachesis.AllReduce

def text : String := include_str "kernel.ptx"
def normText : String := include_str "norm.ptx"

decode_kernel text dependent
decode_kernel normText dependent

end Lachesis.AllReduce
#print axioms Lachesis.AllReduce.text.decoded
#print axioms Lachesis.AllReduce.normText.decoded
