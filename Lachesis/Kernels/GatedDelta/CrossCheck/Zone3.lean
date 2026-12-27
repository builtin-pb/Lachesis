import Kernels.GatedDelta.Cross

namespace Lachesis.GatedDelta
set_option maxRecDepth 100000 in
theorem inverse_same : sameOk .inverse = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem inverse_next : nextOk .inverse = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem past_ok : (pairsOf .inverse .second .inverse (pastT 1 (links .inverse .second .inverse)) && pairsOf .inverse .second .inverse (pastT 2 (links .inverse .second .inverse))) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem late_ok : pairsOf .inverse .second .inverse (lateT (links .inverse .second .inverse)) = true := by decide +kernel
end Lachesis.GatedDelta
