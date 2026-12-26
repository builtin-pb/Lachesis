import Kernels.MegaMoeEightGpus.OwnCross
import Kernels.MegaMoeEightGpus.Fine

/-! # What each thread is owed, as this part takes it -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

/-- Every thread has been told what its lines need. -/
abbrev ToldAll {k : Job} {C : Calls} (W : World k C) : Prop := ∀ (t : Thread k) (i : Nat), i < (W.runs t).length → W.Past t i → Told' W t i
/-- What the launch's copies fetch of the ranks' buffers, rows or results, is a number: whatever stands there before was stored by plain stores. -/
def Fetched {k : Job} {C : Calls} (W : World k C) : Prop := ∀ {r : W.E}, W.Mine r → W.H.Reads r → ¬W.H.Writes r → W.H.obj r = false →
  (∀ l ∈ W.H.fp r, ∃ q < 8, ∃ o, l = bufOf q o ∧ (At.token ≤ o ∧ o < At.sharedInner ∨ 1965103872 ≤ o ∧ o < At.size)) → ∃ n, W.H.rv r = .num n
end Lachesis.MegaMoeEightGpus
