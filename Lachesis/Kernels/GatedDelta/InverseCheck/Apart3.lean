import Kernels.GatedDelta.InverseApart

namespace Lachesis.GatedDelta.Inverse
set_option maxRecDepth 100000 in
theorem apart3 : ((List.range' 96 32).all checks) = true := by decide +kernel
end Lachesis.GatedDelta.Inverse
