import Kernels.SparseAttention.SafetyInputsSite
import Kernels.SparseAttention.RequiredVisit

/-! # No intervening refill of a retained cache byte -/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j r p I b m n z c g : Nat} {e x : H.E} {S : Cursor} {op : AsyncOp}
open Layout

variable {a : Fin k.nctas} {l u y : Nat}

private theorem at_cta (h : t.1.val = a.val)
    (v : Visit k t.1 0 0 (tasks k H.runs t.1) r p I) :
    Visit k a 0 0 (tasks k H.runs a) r p I := by
  rwa [← Fin.ext h]

set_option maxHeartbeats 800000 in
theorem retained (vis : Visit k a 0 0 (tasks k H.runs a) r p I)
    (hj : j < tiles k r) (hl : l < 64) (hu : u < 512) (hy : y < 2)
    (h : Use H a (kv ((I+j)%3) l u y) e n) (wr : H.X.Writes e)
    (lo : 8*(I + resident k r j l)+2 < n) (hi : n < 8*(I+j)+3) : False := by
  obtain ⟨small,stage,_,_,warp,_⟩ :=
    bands (s := (I+j)%3) (by omega) hl hu hy rfl
  cases h with
  | query q =>
    have := vis.compare (at_cta q.cta q.visit)
    omega
  | @gather t _ w p' J b _ _ f =>
    have hb := f.tile
    have same : r = w ∧ I = J := by
      have := vis.compare (at_cta f.cta f.visit)
      omega
    obtain ⟨rfl,rfl⟩ := same
    obtain ⟨_,_,_,skip⟩ := Box.last_fill k r j l
    obtain ⟨_,matchStage,_,_,group⟩ := f.region
    have off := skip b (by omega) (by omega) (by omega)
    rw [warp,← group,f.active] at off
    contradiction
  | rope q => exact (not_le_of_gt small) q.region.1
  | sample q => exact q.noWrite wr
  | @output B wr q =>
    have bit : (!wr).toNat ≤ 1 := by cases wr <;> decide
    obtain ⟨t,w,p',J,cta,_,v,endAt,_⟩ := q.lane
    rcases vis.compare (at_cta cta v) with ⟨_,rfl,_⟩|before|after
    all_goals omega

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.retained
