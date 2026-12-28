import Kernels.FA4Backward.Main.ComputeValueSearch
import Kernels.FA4Backward.Main.ComputeValueBurst
import Kernels.FA4Backward.Main.ComputeValueSegments
import Kernels.FA4Backward.Main.ComputeValueAckQ
import Kernels.FA4Backward.Main.ComputeValueWrites

/-! # Dynamic ordinals of all tensor transfers -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Load Pulse

set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

def readAt {S : Launches} (D : Setup S) (t : S.Thread) (i d g : Nat) :=
  (statBook D t).baseAt i + if d=0 then 3+g else Compute.Transfer.dStart D t i g

def writeAt {S : Launches} (D : Setup S) (t : S.Thread) (i d g : Nat) :=
  (statBook D t).baseAt i + if d=0 then 5+(Compute.a1769 D t i).length+(if g=0 then 12 else 21)
  else Compute.Transfer.dStart D t i g+(if g=0 then 13 else 11)

variable {S : Launches} {D : Setup S} {t : S.Thread}

inductive Location (D : Setup S) (t : S.Thread) : Nat → Act → Prop where
  | mma {k : Nat} {p : Product t} (hw : warp t = 12) (even : block t%2=0)
      (elect : lane t = leader D t)
      (hit : (Issuer.products D t)[k]? = some (.mma p)) :
      Location D t (Issuer.site D t k) (.mma p)
  | read {pc i d g : Nat} (hw : 4 ≤ warp t ∧ warp t < 12)
      (hi : i < work D t) (hd : d < 2) (hg : g < 2) :
      Location D t (readAt D t i d g) (.tcLoad t pc (Compute.readCol t d g))
  | store {pc i d g : Nat} (hw : 4 ≤ warp t ∧ warp t < 12)
      (hi : i < work D t) (hd : d < 2) (hg : g < 2) :
      Location D t (writeAt D t i d g) (.tcStore t pc (Compute.writeCol t d g))
  | final {pc s : Nat} {x : Grad} (hw : 4 ≤ warp t ∧ warp t < 12)
      (hx : x = .k ∨ x = .v) (hs : s < 2) :
      Location D t ((statBook D t).baseAt (work D t)+Final.atBurst D t x s)
        (.tcLoad t pc (Final.column t x s))
  | query {pc i k : Nat} (hw : warp t < 4) (hi : i < work D t) (hk : k < 2) :
      Location D t ((reduceBook D t).baseAt i+2+k) (.tcLoad t pc (64+32*k))

variable {i j g d pc : Nat} {f : List Act}

theorem readHere (hw : 4 ≤ warp t ∧ warp t < 12)
    (hi : i < work D t) (hd : d < 2) (hg : g < 2)
    (eq : j = readAt D t i d g) :
    Location D t j (.tcLoad t pc (Compute.readCol t d g)) :=
  eq.symm ▸ Location.read hw hi hd hg

theorem writeHere (hw : 4 ≤ warp t ∧ warp t < 12)
    (hi : i < work D t) (hd : d < 2) (hg : g < 2)
    (eq : j = writeAt D t i d g) :
    Location D t j (.tcStore t pc (Compute.writeCol t d g)) :=
  eq.symm ▸ Location.store hw hi hd hg

end Lachesis.Backward.Main.Tensor
