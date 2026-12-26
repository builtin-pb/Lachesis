import Kernels.MegaMoe.OwnCross
import Kernels.MegaMoe.Trap

/-! # What each thread is owed, given the experts' totals -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- What each thread is owed at each line it is there. -/
theorem told' {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) : Told' W t i :=
  told_all TN (fun _ _ h h' => no_trap h h') hi hp
end World
end Lachesis.MegaMoe
