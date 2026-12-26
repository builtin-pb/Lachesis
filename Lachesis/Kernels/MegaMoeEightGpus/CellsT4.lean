import Kernels.MegaMoeEightGpus.OwnShutDefs

/-! # The word that says where the column is: no line of a range but the two uses it -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem colP78 : shutFrom (clearB 229760 229764) [146, 3253] 5300 50 = true := by decide +kernel
theorem colP79 : shutFrom (clearB 229760 229764) [146, 3253] 5350 50 = true := by decide +kernel
theorem colP80 : shutFrom (clearB 229760 229764) [146, 3253] 5400 50 = true := by decide +kernel
theorem colP81 : shutFrom (clearB 229760 229764) [146, 3253] 5450 50 = true := by decide +kernel
theorem colP82 : shutFrom (clearB 229760 229764) [146, 3253] 5500 50 = true := by decide +kernel
theorem colP83 : shutFrom (clearB 229760 229764) [146, 3253] 5550 50 = true := by decide +kernel
theorem colP84 : shutFrom (clearB 229760 229764) [146, 3253] 5600 50 = true := by decide +kernel
theorem colP85 : shutFrom (clearB 229760 229764) [146, 3253] 5650 50 = true := by decide +kernel
theorem colP86 : shutFrom (clearB 229760 229764) [146, 3253] 5700 50 = true := by decide +kernel
theorem colP87 : shutFrom (clearB 229760 229764) [146, 3253] 5750 50 = true := by decide +kernel
theorem colP88 : shutFrom (clearB 229760 229764) [146, 3253] 5800 50 = true := by decide +kernel
theorem colP89 : shutFrom (clearB 229760 229764) [146, 3253] 5850 50 = true := by decide +kernel
theorem colP90 : shutFrom (clearB 229760 229764) [146, 3253] 5900 50 = true := by decide +kernel
theorem colP91 : shutFrom (clearB 229760 229764) [146, 3253] 5950 50 = true := by decide +kernel
theorem colP92 : shutFrom (clearB 229760 229764) [146, 3253] 6000 50 = true := by decide +kernel
theorem colP93 : shutFrom (clearB 229760 229764) [146, 3253] 6050 50 = true := by decide +kernel
theorem colP94 : shutFrom (clearB 229760 229764) [146, 3253] 6100 50 = true := by decide +kernel
theorem colP95 : shutFrom (clearB 229760 229764) [146, 3253] 6150 50 = true := by decide +kernel
theorem colP96 : shutFrom (clearB 229760 229764) [146, 3253] 6200 50 = true := by decide +kernel
theorem colP97 : shutFrom (clearB 229760 229764) [146, 3253] 6250 50 = true := by decide +kernel
theorem colP98 : shutFrom (clearB 229760 229764) [146, 3253] 6300 50 = true := by decide +kernel
theorem colP99 : shutFrom (clearB 229760 229764) [146, 3253] 6350 50 = true := by decide +kernel
theorem colP100 : shutFrom (clearB 229760 229764) [146, 3253] 6400 50 = true := by decide +kernel
theorem colP101 : shutFrom (clearB 229760 229764) [146, 3253] 6450 50 = true := by decide +kernel
theorem colP102 : shutFrom (clearB 229760 229764) [146, 3253] 6500 3 = true := by decide +kernel
theorem colF4 {q r : Nat} (hr : r < 50) (h : 78 ≤ q ∧ q < 103) (hp : 1400 + 50 * q + r < 6503) : shutL (clearB 229760 229764) [146, 3253] (1400 + 50 * q + r) = true := by
  obtain ⟨h1, h2⟩ := h
  interval_cases q
  · exact shutFrom_at colP78 (by omega) (by omega)
  · exact shutFrom_at colP79 (by omega) (by omega)
  · exact shutFrom_at colP80 (by omega) (by omega)
  · exact shutFrom_at colP81 (by omega) (by omega)
  · exact shutFrom_at colP82 (by omega) (by omega)
  · exact shutFrom_at colP83 (by omega) (by omega)
  · exact shutFrom_at colP84 (by omega) (by omega)
  · exact shutFrom_at colP85 (by omega) (by omega)
  · exact shutFrom_at colP86 (by omega) (by omega)
  · exact shutFrom_at colP87 (by omega) (by omega)
  · exact shutFrom_at colP88 (by omega) (by omega)
  · exact shutFrom_at colP89 (by omega) (by omega)
  · exact shutFrom_at colP90 (by omega) (by omega)
  · exact shutFrom_at colP91 (by omega) (by omega)
  · exact shutFrom_at colP92 (by omega) (by omega)
  · exact shutFrom_at colP93 (by omega) (by omega)
  · exact shutFrom_at colP94 (by omega) (by omega)
  · exact shutFrom_at colP95 (by omega) (by omega)
  · exact shutFrom_at colP96 (by omega) (by omega)
  · exact shutFrom_at colP97 (by omega) (by omega)
  · exact shutFrom_at colP98 (by omega) (by omega)
  · exact shutFrom_at colP99 (by omega) (by omega)
  · exact shutFrom_at colP100 (by omega) (by omega)
  · exact shutFrom_at colP101 (by omega) (by omega)
  · exact shutFrom_at colP102 (by omega) (by omega)
end Lachesis.MegaMoeEightGpus
