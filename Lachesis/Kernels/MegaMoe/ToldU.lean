import Kernels.MegaMoe.ToldS

/-! # Stores that lie behind the counts -/

namespace Lachesis.MegaMoe
open Front Flow

set_option maxRecDepth 100000

def scaLs : List Nat := [3456, 3457, 3486, 3487, 3516, 3517, 3546, 3547, 3576, 3577, 4091, 4092, 4121, 4122, 4151, 4152, 4181, 4182, 4211, 4212, 4730, 4731, 4760, 4761, 4790, 4791, 4820, 4821, 4850, 4851]
theorem sca_low : (scaLs.all lowOk) = true := by decide +kernel
end Lachesis.MegaMoe
