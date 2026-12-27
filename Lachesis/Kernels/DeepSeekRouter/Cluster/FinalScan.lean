import Kernels.DeepSeekRouter.Cluster.ExactScan
import Kernels.DeepSeekRouter.Cluster.MapEvents
import Kernels.DeepSeekRouter.Cluster.PadBounds

/-! # The two stores derived from the scan -/

namespace Lachesis.Router.Cluster
open Front

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {s : Sheet} {V : Values A.ℓ}

theorem Sheet.Exact.offset (ok : s.Exact t V) (H : History g S A B) (ht : t.1.val = 1)
    (good : s.Good t A.ℓ allow) :
    s.offset t A.ℓ = V.base (rank t) (tid t) := by
  obtain ⟨r,e⟩ := limits H ht
  have cap := (Nat.mul_le_mul_right (tile A.ℓ) (V.up_bound e.le)).trans (padLimit H.contract)
  have count := (V.rank_bound r.le e).trans (V.count_bound _)
  have rows := H.contract.tokens.2
  rw [Sheet.offset,startOf,ok.start H ht good,
    exactSums V e rows ok.hist r.le,Values.base,first]
  omega

theorem Sheet.Exact.padded (ok : s.Exact t V) (H : History g S A B) :
    s.total * tile A.ℓ % 2^32 = first A.ℓ V.expert 256 := by
  rw [ok.total H,first]
  have cap := (Nat.mul_le_mul_right (tile A.ℓ) V.fits).trans (padLimit H.contract)
  exact Nat.mod_eq_of_lt (by omega)

end Lachesis.Router.Cluster
