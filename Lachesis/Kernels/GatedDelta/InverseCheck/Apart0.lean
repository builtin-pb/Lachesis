import Kernels.GatedDelta.InverseApart

namespace Lachesis.GatedDelta.Inverse
set_option maxRecDepth 100000 in
theorem apart0 : ((List.range' 0 32).all checks) = true := by decide +kernel
end Lachesis.GatedDelta.Inverse
