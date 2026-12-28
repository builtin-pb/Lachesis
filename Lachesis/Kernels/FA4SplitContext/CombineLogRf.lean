import Kernels.FA4SplitContext.CombineEpoch

/-! # The log read by each lane comes from its transposed producer -/

namespace Lachesis.FA4SplitContext.Combine.Shared
open Front Flow Prepare Exec

variable {S : Launches} {c : Call} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j k n l m b : Nat} {z z' : State}
  {r : Dispatch.Record} {R R' : Replies} {e w : H.E} {v : Val}
  {P : Path H t (Combine.trace t c p a b R) z 790}

private theorem source_epoch (F : Frame H) (G : Supply H) (A : Active c t b)
    (pt : Point P i (firstBar t c p a b + 1))
    (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨logBytes t,.read .weak .ret v⟩))
    (wr : H.X.Writes w) (no : ¬H.X.Cause e w)
    (W : Writer H w t.2.1.val n u j r) (hr : (H.runs u)[j]? = some r)
    (hu : u.1.val = 2) (ux : u.2.1.val = t.2.1.val)
    (hit : addr t.2.1.val n ∈ logBytes t) :
    u.2.2.val = producer t.2.2.val ∧ H.barIndex u j = 0 := by
  have ht := (H.combine_thread A.third).1
  have bound : producer t.2.2.val < 256 := by unfold producer; omega
  have small := below hit bound
  have same (ha : addr t.2.1.val n ∈ localBytes u (4*slot u.2.2.val) 4) :
      u.2.2.val = producer t.2.2.val := byte_eq ha hit (H.combine_thread hu).1 bound
  by_cases eq : u = t
  · subst u
    rcases W.position A hr (log_checked A P F G) with
        ⟨point,ha⟩|⟨lt,after,_,_,_,event,dst⟩|hi|⟨_,stage⟩
    · exact ⟨same ha,before_round point (log_lt ..).le⟩
    · exact (W.read_past hr pt ev wr no lt after event dst).elim
    · exact (small.not_ge (index_above hi)).elim
    · have := ring_above stage; omega
  have B := A.peer (t:=t) (u:=u) (hu.trans A.third.symm) ux
  obtain ⟨_,⟨Q⟩⟩ := path H hu B.request B.lo B.hi R
  rcases W.position B hr (log_checked B Q F G) with
      ⟨point,ha⟩|⟨_,_,ha,_⟩|hi|⟨_,stage⟩
  · exact ⟨same ha,before_round point (log_lt ..).le⟩
  · have hx := (H.combine_thread hu).1
    have pe := byte_eq ha hit (by unfold producer; omega) bound
    exact (eq (same_thread (hu.trans A.third.symm) ux (producer_inj hx ht pe))).elim
  · exact (small.not_ge (index_above hi)).elim
  · have := ring_above stage; omega

theorem source_position (F : Frame H) (G : Supply H) (A : Active c t b)
    (pt : Point P i (firstBar t c p a b + 1))
    (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨logBytes t,.read .weak .ret v⟩))
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (ww : H.X.In w (addr t.2.1.val n))
    (no : ¬H.X.Cause e w)
    (hit : addr t.2.1.val n ∈ logBytes t)
    (hu : u.1.val = 2) (ux : u.2.1.val = t.2.1.val) (up : u.2.2.val = producer t.2.2.val)
    (Q : Path H u (Combine.trace u c p a b R') z' 790)
    (len : (CScan.front u c p a b).length < Q.done.length) :
    ∃ r, (H.runs u)[Q.along.pos (CScan.front u c p a b).length]? = some r ∧
      Writer H w t.2.1.val n u (Q.along.pos (CScan.front u c p a b).length) r := by
  obtain ⟨u',hu',ux',j,r,hr,W⟩ := at_byte F G R wr ni ww
  obtain ⟨pe,hj⟩ := source_epoch F G A pt ev wr no W hr hu' ux' hit
  obtain rfl := same_thread (t:=u) (u:=u') (hu.trans hu'.symm) (ux.trans ux'.symm) (up.trans pe.symm)
  have B := A.peer (u:=u) (hu.trans A.third.symm) ux
  have ht := (H.combine_thread A.third).1
  have small := below hit (by unfold producer; omega)
  rcases W.position B hr (log_checked B Q F G) with
      ⟨point,_⟩|⟨lt,after,_⟩|hi|⟨_,stage⟩
  · rcases point with ⟨_,rfl⟩|⟨eq,_⟩
    · exact ⟨r,hr,W⟩
    exact (len.ne eq).elim
  · exact ((after_first hu lt after).ne hj.symm).elim
  · exact (small.not_ge (index_above hi)).elim
  · have := ring_above stage; omega

end Lachesis.FA4SplitContext.Combine.Shared
