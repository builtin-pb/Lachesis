import Kernels.GatedDelta.InverseApart

namespace Lachesis.GatedDelta.Inverse
set_option maxRecDepth 100000 in
theorem apart1 : ((List.range' 32 32).all checks) = true := by decide +kernel
end Lachesis.GatedDelta.Inverse
