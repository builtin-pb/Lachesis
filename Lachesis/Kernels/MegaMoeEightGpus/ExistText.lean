import Kernels.MegaMoeEightGpus.Code
import Proofs.Exist.Ended

/-! # What the existence of a run asks of the two texts

Their lines go on to a line or end by an `exit`, and each barrier of a block is for a number that the text fixes.
-/

namespace Lachesis.MegaMoeEightGpus
open Front

theorem lines_some : ((List.range 6503).map line).isEmpty = false := by decide +kernel
theorem lines_stop : stops ((List.range 6503).map line) = true := by decide +kernel
theorem lines_barred : barred 4 ((List.range 6503).map line) = true := by decide +kernel
theorem lines_fixed : fixes (waits ((List.range 6503).map line)) (numbers (waits ((List.range 6503).map line)) ((List.range 6503).map line)) ((List.range 6503).map line) = true := by decide +kernel

theorem DecodedK.checks {d : KDecoded} (h : DecodedK d) : Front.checks d = true := by
  unfold Front.checks
  rw [h.sregs, h.body, lines_stop, lines_fixed]
  change (true && !((List.range 6503).map line).isEmpty && barred 4 ((List.range 6503).map line) && true) = true
  rw [lines_barred, lines_some]
  rfl

set_option maxRecDepth 100000 in
theorem DecodedW.checks {w : KDecoded} (h : DecodedW w) : Front.checks w = true := by
  unfold Front.checks
  rw [h.body, h.sregs]
  decide +kernel

end Lachesis.MegaMoeEightGpus
