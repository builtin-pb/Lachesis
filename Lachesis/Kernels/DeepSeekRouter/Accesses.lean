import Kernels.DeepSeekRouter.Cluster.SurveyData
import Kernels.DeepSeekRouter.Cells

/-! # Data sites in the cluster

The address space in the index is the actual event space. The
iteration count is unknown until the published counts are read.
Only the two cursor sites need the end j of the tile walk. -/

namespace Lachesis.Router.Cluster
open Front

variable {S : Launches}

abbrev addOne (v : Val) : Op Empty .thread :=
  .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) v

inductive Memory (t : S.Thread) (k : KLaunch) (d : Contribution) (s : Sheet) (j : Nat) :
    Nat → Access Location Empty .thread → Space → Prop where
  | param (i ls v) : Memory t k d s j i ⟨ls,.read .weak .ret v⟩ .param
  | store (i ls sem v) (late : 10 < i) : Memory t k d s j i ⟨ls,.write sem v⟩ .global
  | packed (i o v) (active : slot t < 8*rows k) (late : 10 < i) (half : o = 0 ∨ o = 2) (early : i < d.arrived t k) :
      Memory t k d s j i ⟨arrayBytes (S:=S) k t .packed (4*slot t+o) 2,.read .weak .ret v⟩ .global
  | zero : Memory t k d s j 42 ⟨Region.hist.word (rank t) (tid t),.write .weak 0⟩ .shared
  | inc (active : slot t < 8*rows k) (valid : d.high.bits < 256) :
      Memory t k d s j 78 ⟨Region.hist.word (rank t) d.high.bits,addOne d.prior⟩ .shared
  | peer (r : Nat) (hr : r < 8) (live : 8*r < rows k) :
      Memory t k d s j (peerAt k (readAt t k d) r+22+min r 1)
        ⟨Region.hist.word r (tid t),.read .weak .ret (s.counts r).read⟩ .shared
  | total (last : lastLane t) :
      Memory t k d s j (totalAt t k d+7)
        ⟨Region.scan.word (rank t) (warp t),.write .weak (s.scanned k % 2^32)⟩ .shared
  | vector (i w v) (hw : w < 8) (late : vectorAt t k d < i) :
      Memory t k d s j i ⟨Region.scan.word (rank t) w,.read .weak .ret v⟩ .shared
  | offset : Memory t k d s j (j+8)
      ⟨Region.offsets.word (rank t) (tid t),.write .weak (s.offset t k % 2^32)⟩ .shared
  | lookup (v : Val) (active : slot t < 8*rows k) (valid : d.high.bits < 256) :
      Memory t k d s j (routingAt t j + 18)
        ⟨Region.offsets.word (rank t) d.high.bits,.read .weak .ret v⟩ .shared

end Lachesis.Router.Cluster
