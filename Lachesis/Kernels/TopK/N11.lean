import Kernels.TopK.N10
import Kernels.TopK.N12
import Kernels.TopK.S4
import Kernels.TopK.S9

/-! # All ways of a long row together -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- **Every launch that the contract admits has its plan**: each row goes its steps to its end, and leaves there what it should. -/
theorem plan (h : Setup k d) : ∀ F ≥ 16, Plan h (fun t => T0 (k := k) (t := t) F) (mem0 k d) (Given k) (Mine k) (Dl k) (Won k d) 11 37 528 := by
  refine plan_of_full h (N := 0) (B := 200) (n := 6) fun F hF ρ hρ L hL hL3 hL2 _ b0 hb0 hbin htot M Ts hM hh hT => ?_
  have W := wide6 (F := F) h hρ
  by_cases hp : probed b0
  · by_cases hL1 : L < 131072
    · exact clu_cast (by omega) (by omega) (row_probe h hρ (N := 27) (B := 100) (n := 2) W (by omega) hL3 hL2 hL1 hb0 hbin htot hp hM hh hT)
    · exact clu_cast (by omega) (by omega) (row_listed h hρ (N := 27) (B := 100) (n := 2) (by omega) hL3 hL2 (by omega) hb0 hbin htot hp hM hh hT)
  · exact clu_cast (by omega) (by omega) (row_single h hρ (N := 27) (B := 100) (n := 0) W hF hL3 hL2 hb0 hbin htot hp hM hh hT)

/-- **Every launch that the contract admits is safe.** -/
theorem safe (h : Setup k d) : (k.prog d).Safe := safe_of_plan h (T0 := fun F t => T0 F) (fun F l t hl => follows h t F l hl) (plan h)
end Lachesis.TopK
#print axioms Lachesis.TopK.safe
