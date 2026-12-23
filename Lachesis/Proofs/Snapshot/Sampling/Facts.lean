import Proofs.Snapshot.Sampling.Decode.Program
import Proofs.Snapshot.Sampling.Lockstep.Setup

/-! # The sampling kernel's code, checked once: `line`, `size`, `code_at`, `table`, `written`, `fixed` and `reach` (`Setup.lean`) -/

namespace Lachesis.Samp
open Front Lockstep

kernel_code text program 1506
  (Shared.hosted (array := "_ZN10flashinfer8sampling13smem_samplingE") (align := 16) (base := 1024) (size := 0) (init := []))

end Lachesis.Samp
