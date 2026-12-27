import Kernels.DeepSeekRouter.Cluster.ExactScan
import Kernels.DeepSeekRouter.Cluster.Placed
import Kernels.DeepSeekRouter.Cluster.MapEvents
import Kernels.DeepSeekRouter.Cluster.HeadWrites
import Kernels.DeepSeekRouter.Cluster.Positions
import Kernels.DeepSeekRouter.Cluster.TileFacts

/-! # A thread with exact replies

The continuation exists even when only a prefix of its records has been
issued. The labels on tile writes distinguish individual vector elements. -/

namespace Lachesis.Router.Cluster
open Front

variable {S : Launches} {k : KLaunch}

structure Trace (t : S.Thread) (V : Values k) (weight : Nat → Nat) where
  u : Told
  v : Told
  d : Contribution
  s : Sheet
  z : Suffix
  j : Nat
  zs : Stores
  allow : Record → Prop
  good : s.Good t k allow
  exactScan : s.Exact t V
  tile : Covers k (upTo k V.expert (tid t)) (count k V.expert (tid t))
    (fun m => m%8 = rank t ∧ m < tilesOf k V.expert (tid t)) zs
  active : slot t < 8*rows k → d.high.bits = V.expert (slot t) ∧ d.low.bits = weight (slot t)
  live : slot t < 8*rows k → d.high.bits < 256 →
    d.ticket = V.ticket (slot t) ∧ z.offset.value = V.base (rank t) d.high.bits ∧
      TokenStore t k (placed d z.offset) z.token

namespace Trace

variable {t : S.Thread} {V : Values k} {weight : Nat → Nat} (R : Trace t V weight)

noncomputable def events : Events :=
  headEvents t k R.u R.v R.d ++ R.s.events t k R.d ++
    emit t k (upTo k V.expert (tid t)) (count k V.expert (tid t)) R.zs ++
    R.z.events t k R.d R.s R.j

def mapsAt := beforeMaps R.d (routingAt t R.j)

inductive Origin : Nat → Nat → Arr → Nat → Nat → Prop
  | weightStore (active : slot t < 8*rows k) :
    Origin (R.d.afterAtom+2) 0 .weight (slot t) (weight (slot t))
  | forward (active : slot t < 8*rows k) :
    Origin (R.mapsAt+3) 0 .placeOf (slot t)
      (if V.expert (slot t) < 256 then V.place (slot t) else 0xffffffff)
  | inverse (active : slot t < 8*rows k) (valid : V.expert (slot t) < 256) :
    Origin (R.mapsAt+17) 0 .tokenAt (V.place (slot t)) (slot t/8)
  | padded (last : lastWarp t) (won : chosen t) :
    Origin (R.j+24) 0 .padded 0 (first k V.expert 256)
  | tiles (last : lastWarp t) (won : chosen t) :
    Origin (R.j+25) 0 .tiles 0 (upTo k V.expert 256)
  | batch {i j} (op : (i,.batch j) ∈ R.zs) :
    Origin i 0 .batch (upTo k V.expert (tid t)+j) (tid t)
  | limit {i j} (op : (i,.limit j) ∈ R.zs) :
    Origin i 0 .limit (upTo k V.expert (tid t)+j)
      (tileStop k (upTo k V.expert (tid t)) (count k V.expert (tid t)) j)
  | pad {i j p n l} (op : (i,.padding j p n) ∈ R.zs) (lane : l < n) :
    Origin i l .tokenAt (p+l) 0xffffffff

end Trace
end Lachesis.Router.Cluster
