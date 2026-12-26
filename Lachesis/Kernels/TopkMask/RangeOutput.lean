import Kernels.TopkMask.RangeCopy
import Kernels.TopkMask.LaneVector
import Kernels.TopkMask.RangeOutputs

/-! # What a copied row and a masked row store -/

namespace Lachesis.TopkMask
open Front VectorPass
variable {S : Launches}

theorem Copy.split (t : S.Thread) (r : Nat) (tail : Route) (m : Nat) (o : Replies) :
    Copy.script t r tail m o = Copy.script t r Script.finish m o ++
      tail m (fun j => o (j + count t)) :=
  VectorPass.split t r _ (Copy.writes t r) tail m o

theorem Copy.outputs (t : S.Thread) (r m : Nat) (o : Replies) :
    Outputs t r id (tag 91 102 105 (count t)) (tag 93 104 106 (count t))
      o (Copy.script t r Script.finish m o) := by
  rw [Copy.records]
  simpa only [Script.finish, List.append_nil, List.map_id] using
    VectorPass.outputs t r id (tag 91 102 105 (count t)) (tag 93 104 106 (count t)) o

theorem Lane.masked_split (t : S.Thread) (r p : Nat) (tail : Route) (m : Nat) (o : Replies) :
    Lane.masked t r p tail 0 m o = Lane.masked t r p Script.finish 0 m o ++
      tail m (fun j => o (j + count t)) :=
  VectorPass.split t r _ (Lane.maskStores t r p) tail m o

theorem Lane.outputs (t : S.Thread) (r p m : Nat) (o : Replies) :
    Outputs t r (fun x => mask x p) (tag 658 794 805 (count t)) (tag 669 804 814 (count t))
      o (Lane.masked t r p Script.finish 0 m o) := by
  rw [Lane.masked, VectorPass.records]
  simp only [Script.finish, List.append_nil, Lane.maskStores]
  exact VectorPass.outputs t r _ _ _ o

end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Copy.outputs
#print axioms Lachesis.TopkMask.Lane.outputs
