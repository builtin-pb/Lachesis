import Kernels.MegaMoeEightGpus.OwnShutDefs

/-! # The word that says where the column is: no line of a range but the two uses it -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem colP26 : shutFrom (clearB 229760 229764) [146, 3253] 2700 50 = true := by decide +kernel
theorem colP27 : shutFrom (clearB 229760 229764) [146, 3253] 2750 50 = true := by decide +kernel
theorem colP28 : shutFrom (clearB 229760 229764) [146, 3253] 2800 50 = true := by decide +kernel
theorem colP29 : shutFrom (clearB 229760 229764) [146, 3253] 2850 50 = true := by decide +kernel
theorem colP30 : shutFrom (clearB 229760 229764) [146, 3253] 2900 50 = true := by decide +kernel
theorem colP31 : shutFrom (clearB 229760 229764) [146, 3253] 2950 50 = true := by decide +kernel
theorem colP32 : shutFrom (clearB 229760 229764) [146, 3253] 3000 50 = true := by decide +kernel
theorem colP33 : shutFrom (clearB 229760 229764) [146, 3253] 3050 50 = true := by decide +kernel
theorem colP34 : shutFrom (clearB 229760 229764) [146, 3253] 3100 50 = true := by decide +kernel
theorem colP35 : shutFrom (clearB 229760 229764) [146, 3253] 3150 50 = true := by decide +kernel
theorem colP36 : shutFrom (clearB 229760 229764) [146, 3253] 3200 50 = true := by decide +kernel
theorem colP37 : shutFrom (clearB 229760 229764) [146, 3253] 3250 50 = true := by decide +kernel
theorem colP38 : shutFrom (clearB 229760 229764) [146, 3253] 3300 50 = true := by decide +kernel
theorem colP39 : shutFrom (clearB 229760 229764) [146, 3253] 3350 50 = true := by decide +kernel
theorem colP40 : shutFrom (clearB 229760 229764) [146, 3253] 3400 50 = true := by decide +kernel
theorem colP41 : shutFrom (clearB 229760 229764) [146, 3253] 3450 50 = true := by decide +kernel
theorem colP42 : shutFrom (clearB 229760 229764) [146, 3253] 3500 50 = true := by decide +kernel
theorem colP43 : shutFrom (clearB 229760 229764) [146, 3253] 3550 50 = true := by decide +kernel
theorem colP44 : shutFrom (clearB 229760 229764) [146, 3253] 3600 50 = true := by decide +kernel
theorem colP45 : shutFrom (clearB 229760 229764) [146, 3253] 3650 50 = true := by decide +kernel
theorem colP46 : shutFrom (clearB 229760 229764) [146, 3253] 3700 50 = true := by decide +kernel
theorem colP47 : shutFrom (clearB 229760 229764) [146, 3253] 3750 50 = true := by decide +kernel
theorem colP48 : shutFrom (clearB 229760 229764) [146, 3253] 3800 50 = true := by decide +kernel
theorem colP49 : shutFrom (clearB 229760 229764) [146, 3253] 3850 50 = true := by decide +kernel
theorem colP50 : shutFrom (clearB 229760 229764) [146, 3253] 3900 50 = true := by decide +kernel
theorem colP51 : shutFrom (clearB 229760 229764) [146, 3253] 3950 50 = true := by decide +kernel
theorem colF2 {q r : Nat} (hr : r < 50) (h : 26 ≤ q ∧ q < 52) (hp : 1400 + 50 * q + r < 6503) : shutL (clearB 229760 229764) [146, 3253] (1400 + 50 * q + r) = true := by
  obtain ⟨h1, h2⟩ := h
  interval_cases q
  · exact shutFrom_at colP26 (by omega) (by omega)
  · exact shutFrom_at colP27 (by omega) (by omega)
  · exact shutFrom_at colP28 (by omega) (by omega)
  · exact shutFrom_at colP29 (by omega) (by omega)
  · exact shutFrom_at colP30 (by omega) (by omega)
  · exact shutFrom_at colP31 (by omega) (by omega)
  · exact shutFrom_at colP32 (by omega) (by omega)
  · exact shutFrom_at colP33 (by omega) (by omega)
  · exact shutFrom_at colP34 (by omega) (by omega)
  · exact shutFrom_at colP35 (by omega) (by omega)
  · exact shutFrom_at colP36 (by omega) (by omega)
  · exact shutFrom_at colP37 (by omega) (by omega)
  · exact shutFrom_at colP38 (by omega) (by omega)
  · exact shutFrom_at colP39 (by omega) (by omega)
  · exact shutFrom_at colP40 (by omega) (by omega)
  · exact shutFrom_at colP41 (by omega) (by omega)
  · exact shutFrom_at colP42 (by omega) (by omega)
  · exact shutFrom_at colP43 (by omega) (by omega)
  · exact shutFrom_at colP44 (by omega) (by omega)
  · exact shutFrom_at colP45 (by omega) (by omega)
  · exact shutFrom_at colP46 (by omega) (by omega)
  · exact shutFrom_at colP47 (by omega) (by omega)
  · exact shutFrom_at colP48 (by omega) (by omega)
  · exact shutFrom_at colP49 (by omega) (by omega)
  · exact shutFrom_at colP50 (by omega) (by omega)
  · exact shutFrom_at colP51 (by omega) (by omega)
end Lachesis.MegaMoeEightGpus
