import Tools.Decode.Command

/-! # The three B300 entries. Both producer formats use the same cluster. -/

namespace Lachesis.Router
open Front

def fp32 : String := include_str "fp32.ptx"
def bf16 : String := include_str "bf16.ptx"
def cluster : String := include_str "kernel.ptx"

decode_kernel fp32 dependent
decode_kernel bf16 dependent
decode_kernel cluster dependent

end Lachesis.Router
