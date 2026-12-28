import Kernels.FA4SplitContext.CombineReceive
import Kernels.FA4SplitContext.CombineSharedPost
import Kernels.FA4SplitContext.CombineSecond
import Kernels.FA4SplitContext.CombineResolve

/-! # Lane zero broadcasts the last contributing split -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j k n l m b pc x : Nat} {z : State}
  {P : Lane H t b z} {e : H.E} {v : Val}

theorem Checked.before {xs n} {P : Path H t xs z n} (h : Checked P j) (le : i ≤ j) : Checked P i :=
  fun _ hr vis => le.trans (h hr vis)

theorem leader_of {u : S.Thread} (ht : t.2.2.val < 256) (hu : u.2.2.val%32 = 0)
    (hl : Shared.addr t.2.1.val n ∈ indexBytes t) (hr : Shared.addr t.2.1.val n ∈ indexBytes u) :
    u.2.2.val = 32*(t.2.2.val/32) := by
  have a := Shared.at_addr hl
  have b := Shared.at_addr hr
  omega

set_option maxHeartbeats 1200000 in
theorem index_value (F : Frame H) (G : Supply H) (U : H.Units) (A : Active c t b)
    (pt : Point P i (secondBar t c p a b + 1))
    (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨indexBytes t,.read .weak .ret v⟩)) :
    v = .num (lastSplit ((expected H t b).padded (c.count b)) 0) ∧ Shared.SafeRead H e := by
  have lane_lt := (H.combine_thread A.third).1
  obtain ⟨u,same,ux,uid⟩ := exists_tid H A.third (show 32*(t.2.2.val/32) < 256 by omega)
  have B := A.peer (u:=u) (congrArg Fin.val same) ux
  have lead : u.2.2.val%32 = 0 := by omega
  have warp : u.2.2.val/32 = t.2.2.val/32 := by omega
  obtain ⟨z',⟨Q⟩⟩ := lane H B
  have guard := index_checked F G U B Q
  have valid : firstBar u c p a b+18 < secondBar u c p a b := by
    rw [secondBar,if_pos lead]; omega
  have stage := visible_epoch A.third pt (Nat.lt_succ_self _)
  obtain ⟨enough,r,hr,shape,vis,path⟩ := receive A.third same ux ev stage
    (guard.before (Nat.le_succ _)) valid (index_entry lead)
  cases shape
  obtain ⟨d,event⟩ := vis (k:=0) (j:=0) rfl
  have cause := H.ok.base_cause (path event) (proxy_own event) (proxy_own ev)
    (by rw [Exec.address,event,Exec.address,ev]; rfl)
  have bytes : indexBytes u = indexBytes t :=
    Shared.same_bytes (congrArg Fin.val same) ux (by rw [warp])
  have fit : lastSplit ((expected H t b).padded (c.count b)) 0 < 2^32 := higher_lt ..
  refine Shared.resolve A.third ev fit (by rw [Writes,acc?,event]; rfl) (not_init_own event)
    ((Shared.fp event).trans bytes) ?_ cause ?_
  · rw [wv,acc?,event]
    simp only [History.combine_lane,lead,padded_same H b ux warp,Nat.mod_eq_of_lt fit]
    rfl
  intro w n hit wr ni ww _
  have above := Shared.index_above hit
  have below : n < 1152 := by have := Shared.at_addr hit; omega
  obtain ⟨u',hu',ux',j,r,hj,W⟩ := Shared.at_byte F G (expected H t b) wr ni ww
  have C := A.peer (u:=u') (hu'.trans A.third.symm) ux'
  obtain ⟨_,⟨Q'⟩⟩ := lane H C
  obtain ⟨_,lead',hit'⟩ := W.index C hj (index_checked F G U C Q') above below
  have uid' := leader_of lane_lt lead' hit hit'
  have same' := same_thread (t:=u') (u:=u) (hu'.trans B.third.symm)
    (ux'.trans ux.symm) (uid'.trans uid.symm)
  subst u'
  obtain ⟨point,_,_⟩ := W.index B hj guard above below
  obtain rfl : j = Q.along.pos (firstBar u c p a b+18) :=
    point.elim And.right fun eq => (enough.ne eq.1).elim
  cases hj.symm.trans hr
  obtain ⟨_,_,h⟩ := W.single rfl
  exact .inl (H.singleton hr h event)

theorem loop_checked (F : Frame H) (G : Supply H) (U : H.Units) (A : Active c t b)
    (P : Lane H t b z) : Checked P (secondBar t c p a b + 2) := by
  refine (index_checked F G U A P).next index_read ?_
  rintro i _ pt hr ⟨v,rfl⟩ vis
  obtain ⟨e,ev⟩ := vis (k:=0) (j:=0) rfl
  rw [(index_value F G U A pt ev).1]
  rfl

#print axioms index_value
end Lachesis.FA4SplitContext.Combine
