import Kernels.MegaMoeEightGpus.DataThere
import Kernels.MegaMoeEightGpus.DataFrom
import Kernels.MegaMoeEightGpus.DataSent
import Kernels.MegaMoeEightGpus.FineT
import Kernels.MegaMoeEightGpus.PoolO
import Kernels.MegaMoeEightGpus.BetweenFetch

/-! # What stands in the ring for a row, in a run that has ended -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Num

variable {k : Job} {C : Calls} {W : World k C} {p q x c : Nat}

theorem ring_facts (F : Finished W) : RingFacts W := by
  have S := F.totals.toSums
  have TN : ToldAll W := World.told_all S F.counted
  have T := F.totals.count
  have hr : ∀ {p : Nat}, 643 ≤ p ∧ p < 777 → Turning p := fun h => ⟨by omega, by omega⟩
  exact {
    told := TN
    put := World.put_for S TN
    puts := fun hi hp hd h _ => World.put_there S hi hp hd h
    known := turns_known S T F.lone F.slots
    one := turns_one S T F.lone F.slots
    low := fun hi hp h => (place_lt S hi hp (hr h)).trans (by decide)
    once := fun hi hj hp hq h1 h2 h => place_once S hi hj hp hq (hr h1) (hr h2) h
    same := fun hi hj hp hq h1 h2 hm hn => place_same S hi hj hp hq (hr h1) (hr h2) hm hn
    row := row_from TN fun _ re _ _ hl => Run.fetched F.uses re hl }

/-- **What stands in the ring for a row**: its numbers and scales, as its rank's writer had them from the host. -/
theorem seeded_there (F : Finished W) (A : Sits W false p q x c) :
    (∀ z < 7168, W.Wrote (buf k (At.row + 7168 * p + z)) (given k.S (MegaMoeEightGpus.source k.j q) (7168 * x + z))) ∧ ∀ i < 224, W.Wrote (buf k (ring.scaleAt At.rowScale p i)) (given k.S (MegaMoeEightGpus.source k.j q) (At.scale - At.token + 224 * x + i)) := by
  have G := ring_facts F
  obtain ⟨a1, a2, -⟩ := ring_written F G A
  exact ⟨fun z hz => ⟨a1 z hz, fun w m h => (ring_leaves F G A m h).1 z hz⟩, fun i hi => ⟨a2 i hi, fun w m h => (ring_leaves F G A m h).2.1 i hi⟩⟩
end Lachesis.MegaMoeEightGpus
