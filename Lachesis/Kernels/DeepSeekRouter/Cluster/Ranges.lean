import Kernels.DeepSeekRouter.Cluster.PadBounds
import Kernels.DeepSeekRouter.Inverse

/-! # Output ranges for each expert -/

namespace Lachesis.Router.Cluster.Values
open Front

variable {k : KLaunch} (V : Values k)

theorem tiles_lt {e j : Nat} (he : e < 256) (hj : j < tilesOf k V.expert e) :
    upTo k V.expert e + j < upTo k V.expert 256 := by
  have h := V.up_mono he
  rw [V.up_succ] at h
  omega

theorem hi_le {e j : Nat} (hj : j < tilesOf k V.expert e) :
    tileHi k (upTo k V.expert e) j ≤ first k V.expert (e+1) := by
  unfold tileHi first
  rw [V.up_succ]
  exact Nat.mul_le_mul_right _ (by omega)

theorem end_le {e : Nat} (he : e ≤ 256) :
    first k V.expert e ≤ first k V.expert 256 :=
  Nat.mul_le_mul_right _ (V.up_mono he)

theorem pad_range {e j p n l : Nat} (hj : j < tilesOf k V.expert e)
    (lo : tileStop k (upTo k V.expert e) (count k V.expert e) j ≤ p)
    (hi : p+n ≤ tileHi k (upTo k V.expert e) j) (lane : l < n) :
    stop k V.expert e ≤ p+l ∧ p+l < first k V.expert (e+1) := by
  change min (tileHi k (upTo k V.expert e) j) (stop k V.expert e) ≤ p at lo
  have := V.hi_le hj
  omega

theorem pad_tile {e j p n l : Nat} (ht : 0 < tile k) (hj : j < tilesOf k V.expert e)
    (lo : tileStop k (upTo k V.expert e) (count k V.expert e) j ≤ p)
    (hi : p+n ≤ tileHi k (upTo k V.expert e) j) (lane : l < n) :
    (p+l) / tile k = upTo k V.expert e + j := by
  obtain ⟨h,_⟩ := V.pad_range hj lo hi lane
  have low : j * tile k < count k V.expert e := by
    change j+1 ≤ tilesOf k V.expert e at hj
    rw [tilesOf,Nat.le_div_iff_mul_le ht] at hj
    rw [Nat.succ_mul] at hj
    omega
  refine Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul ht).mpr ?_))
    ((Nat.le_div_iff_mul_le ht).mpr ?_)
  · change p+l < tileHi k (upTo k V.expert e) j
    omega
  · rw [Nat.add_mul]
    unfold stop first at h
    omega

end Lachesis.Router.Cluster.Values
