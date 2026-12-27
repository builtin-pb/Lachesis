import Kernels.SparseAttention.HangControl
import Kernels.SparseAttention.HangTile
import Kernels.SparseAttention.HangReuse

/-! # Every wait is supplied by lower-ranked arrivals -/

namespace Lachesis.SparseAttention.Progress
open Front
variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {n o p : Nat} {z : Job}

theorem Pulse.supplied (hz : z ∈ work k H.runs t.1) (w : Pulse t z (wait n o p)) :
    Supplied H t.1 n o p := by
  cases w with
  | response => exact responseSupply hz
  | accept => exact acceptSupply hz
  | maskFree _ _ hj => exact maskReuse hz hj
  | rotaryFree _ hj => exact rotaryReuse hz hj
  | rotaryStart => exact ropeDoneSupply hz (by omega)
  | storeFree => exact storeSupply hz (by unfold time; split <;> omega)
  | qFree => exact qDoneSupply hz (by unfold time; omega)
  | mainFree _ hj => exact mainReuse hz hj
  | ropeReady => exact ropeSupply hz
  | qReady => exact qSupply hz
  | scoreFree _ hj => exact scoreReuse hz hj
  | rotaryReady _ hj => exact rotarySupply hz hj
  | qStart => exact qDoneSupply hz (by omega)
  | mainReady _ hj hh => exact mainSupply hz hj hh
  | pReady _ hj => exact pSupply hz hj
  | scores _ hj => exact scoresSupply hz hj
  | mask _ hj => exact maskSupply hz hj
  | finished => exact finishedSupply hz
  | received _ hj => exact receivedSupply hz hj

end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.Pulse.supplied
