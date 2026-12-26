import Kernels.Sampler.Text
import Kernels.Sampler.Lockstep.Setup

/-! # The sampling kernel's code, checked once: `line`, `size`, `code_at`, `table`, `written`, `fixed` and `reach` (`Setup.lean`) -/

namespace Lachesis.Sampler
open Front Lockstep

kernel_code text 1506
  (Shared.hosted (array := "_ZN10flashinfer8sampling13smem_samplingE") (align := 16) (base := 1024) (size := 0) (init := []))

end Lachesis.Sampler
