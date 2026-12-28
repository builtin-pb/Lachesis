import Kernels.FA4SplitContext.CombineCommits
import Kernels.FA4SplitContext.CombineEpoch
import Kernels.FA4SplitContext.CombineFilled

/-! # Ordering the old log bytes before their replacement weights

This is needed even for padding, since the destination word of the
transpose is reused in place. The thread storing a replacement has
already passed barrier zero.
-/

namespace Lachesis.FA4SplitContext.Combine.Shared
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j k n l m b pc x : Nat} {z : State}
  {R : Replies} {r : Record} {Q : Path H u (Combine.trace u c p a b R) z 790} {w d : H.E}

theorem Writer.before_weight (W : Writer H w x n u i r) (U : H.Units)
    (ht : t.1.val = 2) (same : u.1 = t.1) (ux : u.2.1.val = t.2.1.val)
    (hr : (H.runs u)[i]? = some r) (wr : H.X.Writes w)
    (checked : Checked Q (firstBar u c p a b))
    (pt : Point Q i (CScan.front u c p a b).length)
    {off} {op : Op Empty .thread}
    (posted : H.X.ev d = .own t (t,j) 0 (.acc ⟨localBytes t off 4,op⟩))
    (epoch : 0 < H.barIndex t j) (py : H.X.proxy d = .generic)
    (ordinary : H.X.tcgen05 d = false) : H.X.Cause w d := by
  obtain ⟨xA,arr,_,reach⟩ := H.prior_arrival (barriers H) ht posted same ux epoch
    ordinary
  obtain ⟨h,_,bar,_,_,atA⟩ := H.bar_arrival t (barriers H) ht arr
  have done := first_through checked atA bar
  have enough := (log_lt ..).trans_le done.1
  obtain rfl : i = Q.along.pos (CScan.front u c p a b).length :=
    pt.elim And.right fun eq => (enough.ne eq.1).elim
  have vis := H.visible_before atA (done.2 _ (log_lt ..)) hr
  have shape := pt.shape log_index hr
  unfold initialLog logs at shape
  split at shape
  · obtain ⟨v,rfl⟩ := shape
    obtain ⟨e,y,w',D⟩ := filled U hr vis
    obtain rfl := D.unique hr W wr
    obtain ⟨j,lt,wait,atWait,commits⟩ := done.four atA log_commits D.issue
    have edge := CausalPo.ordinary (H.po atWait atA (.inl lt))
      (by simp [tcgen05,atWait]) (by simp [tcgen05,atA])
    have ne : w ≠ d := by rintro rfl; cases D.write.symm.trans posted
    exact fill_before D.write D.async atWait commits (edge.base.trans reach) ne
      py (by rw [Exec.address,D.write,Exec.address,posted]; rfl)
  obtain ⟨_,_,event⟩ := W.single shape
  have edge := CausalPo.ordinary (H.po event atA (.inl (done.2 _ (log_lt ..))))
    (by simp [tcgen05,event]) (by simp [tcgen05,atA])
  exact H.ok.base_cause (edge.base.trans reach) (proxy_own event)
    py (by rw [Exec.address,event,Exec.address,posted]; rfl)

end Lachesis.FA4SplitContext.Combine.Shared
