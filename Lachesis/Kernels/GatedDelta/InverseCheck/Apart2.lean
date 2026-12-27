import Kernels.GatedDelta.InverseApart

namespace Lachesis.GatedDelta.Inverse
set_option maxRecDepth 100000 in
theorem apart2 : ((List.range' 64 32).all checks) = true := by decide +kernel
end Lachesis.GatedDelta.Inverse
