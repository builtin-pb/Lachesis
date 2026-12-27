import Tools.Decode.Command

namespace Lachesis.GatedDelta

def text : String := include_str "kernel.ptx"
decode_kernel text

end Lachesis.GatedDelta
