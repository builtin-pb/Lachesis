import Kernels.FA4SplitContext.CombineFuture
import Kernels.FA4SplitContext.CombineTimeline
import Kernels.FA4SplitContext.CombineSharedPost

/-! # Each ring word belongs to its thread

No later action, including after a disputed reply, can write a byte
of another lane's sixteen-byte vectors.
-/

namespace Lachesis.FA4SplitContext.Combine.Shared
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j k n l m b pc x : Nat} {z : State}
  {R : Replies} {r : Record}
  {P : Path H t (Combine.trace t c p a b R) z 790} {w : H.E}

theorem stage_offset (hm : addr x n ∈ stage t k) :
    ∃ j < 16, ring k t.2.2.val+j = n := by
  obtain ⟨_,lo,hi⟩ := at_addr hm
  exact ⟨n-ring k t.2.2.val,by omega,by omega⟩

theorem Writer.private_ring (W : Writer H w x n t i r) (A : Active c t b)
    (hr : (H.runs t)[i]? = some r) (checked : Checked P (firstBar t c p a b + 1))
    (large : 1152 ≤ n) : ∃ s, addr x n ∈ stage t s := by
  have limit := (H.combine_thread A.third).1
  rcases W.position A hr checked with ⟨_,hit⟩|⟨_,_,hit,_⟩|hit|ring
  · have := below hit limit; omega
  · have := below hit (by unfold producer; omega); omega
  · have := at_addr hit; omega
  exact ring

theorem resident (F : Frame H) (G : Supply H) (A : Active c t b) (R : Replies)
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (hit : H.X.In w (addr t.2.1.val n))
    (vec : addr t.2.1.val n ∈ stage t k) :
    ∃ i r, (H.runs t)[i]? = some r ∧ Writer H w t.2.1.val n t i r := by
  obtain ⟨u,hu,ux,i,r,hr,W⟩ := at_byte F G R wr ni hit
  have B := A.peer (u:=u) (hu.trans A.third.symm) ux
  obtain ⟨_,⟨Q⟩⟩ := path H hu B.request B.lo B.hi R
  obtain ⟨s,found⟩ := W.private_ring B hr (log_checked B Q F G) (ring_above vec)
  obtain ⟨_,hj,hj'⟩ := stage_offset found
  obtain ⟨_,hk,hk'⟩ := stage_offset vec
  have same := ring_same (H.combine_thread hu).1 (H.combine_thread A.third).1 hj hk
    (hj'.trans hk'.symm)
  have eq := same_thread (t:=u) (u:=t) (hu.trans A.third.symm) ux same.1
  subst u
  exact ⟨_,_,hr,W⟩

theorem Writer.ring_unit (W : Writer H w x n t i r) (ht : t.1.val = 2)
    (hr : (H.runs t)[i]? = some r) (pt : Point P i j) (large : 1152 ≤ n) : r.unit ≠ [] := by
  have limit := (H.combine_thread ht).1
  rcases Nat.lt_trichotomy j (firstBar t c p a b) with lt|rfl|gt
  · rcases pre_arrival pt lt hr with cold|⟨_,shape⟩
    · intro empty
      cases W with
      | own _ mem wr hit => exact cold.own _ mem wr _ _ hit
      | unit _ _ mem => simp [empty] at mem
    unfold initialLog logs at shape
    split at shape
    · obtain ⟨_,rfl⟩ := shape
      simp [copiedBytes]
    have := below (W.single shape).1 limit
    omega
  · exact (W.at_bar (pt.shape first_index hr)).elim
  have pos := gt.trans_le (pt.through le_rfl).1
  have late := (pt.through le_rfl).2 _ gt
  obtain ⟨e,k,y,ev⟩ := W.seen
  have lower := first_size t c p a b
  have start := started P ht (by omega) ev
    ((P.along.strict (by omega : 20 < firstBar t c p a b)).trans late)
  obtain ⟨_,_,sent⟩ := arrival_of ht pos first_index
  obtain ⟨s,z,held,past,st⟩ := after_barrier H ht start
    (lower.trans (P.along.strict.id_le _)) (.inl rfl) sent late hr
  have all := writes H ht held (by omega) st
  intro empty
  cases W with
  | own _ mem wr hit =>
    rcases all.1 _ mem wr _ _ hit with ⟨_,eq⟩|⟨_,eq⟩ <;> rw [eq] at hit
    · have := below hit (by unfold producer; omega); omega
    have := at_addr hit; omega
  | unit _ _ mem => simp [empty] at mem

theorem Writer.past_vector (W : Writer H w x n t i r) (ht : t.1.val = 2)
    (hr : (H.runs t)[i]? = some r) (le : i ≤ P.pre.length)
    (large : 1152 ≤ n) (small : R.trips (c.count b) ≤ 9) :
    ∃ j k, Point P i j ∧ (k < 3 ∨ k < R.trips (c.count b)) ∧ j+1 = close R t c p a b k ∧
      addr x n ∈ stage t k ∧ ∃ v, r = copiedBytes ((blocks R c p t b).src k) (stage t k) v := by
  obtain ⟨j,x,pt,hx,shape⟩ := at_point P le hr W.event
  rcases copies_at small hx shape (W.ring_unit ht hr pt large) with ⟨_,eq⟩|⟨k,lim,pos,v,eq⟩
  · have := below (W.copy eq).1 (H.combine_thread ht).1
    omega
  exact ⟨j,k,pt,lim,pos,(W.copy eq).1,v,eq⟩

end Lachesis.FA4SplitContext.Combine.Shared
