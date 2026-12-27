import Kernels.GatedDelta.Cross

namespace Lachesis.GatedDelta
set_option maxRecDepth 100000 in
theorem rest_same : sameOk .rest = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rest_next : nextOk .rest = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem decayed_same : sameOk .decayed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem decayed_next : nextOk .decayed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ahead_ok : pairsOf .state .state .second (aheadT (links .state .state .second)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem back_ok : pairsOf .state .second .state backT = true := by decide +kernel
end Lachesis.GatedDelta
