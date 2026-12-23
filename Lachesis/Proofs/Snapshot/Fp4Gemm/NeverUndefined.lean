import Proofs.Snapshot.Fp4Gemm.Reckoned
import Proofs.Snapshot.Fp4Gemm.Handle
import Proofs.Snapshot.Fp4Gemm.Undefined

/-! # No launch is undefined -/
namespace Lachesis.Fp4
open Front

variable {ℓ : KLaunch}

/-- **No launch of the host is undefined.** -/
theorem defined (h : Host ℓ) : ¬(ℓ.prog program).Undefined :=
  defined_of reckoned h fun v _ _ all R won =>
    handle_zero R (Kept.full all) reckoned h won (steps_all reckoned h) (fetches_all v reckoned h)

end Lachesis.Fp4
