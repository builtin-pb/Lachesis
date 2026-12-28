import Kernels.FA4SplitContext.CombineWrites

/-! # Shared write pairs outside the transpose

Only lane zero of a warp stores its last contributing split. Each
reused slot of the ring belongs to a single thread, and the four prior
commits and their wait precede every reuse. -/

namespace Lachesis.FA4SplitContext.Combine.Shared
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {t u : S.Thread} {p f a : Launched}
  {H : History c S p f a} {i j b x n : Nat} {z : State} {w d : H.E} {r s : Record}

theorem index_pair (F : Frame H) (G : Supply H) (U : H.Units) (A : Active c t b)
    (pres : H.Present t) (lo : 1024 ≤ n) (hi : n < 1152)
    (hr : (H.runs t)[i]? = some r) (W : Writer H w t.2.1.val n t i r)
    (hu : u.1.val = 2) (ux : u.2.1.val = t.2.1.val)
    (hs : (H.runs u)[j]? = some s) (D : Writer H d t.2.1.val n u j s) : w = d := by
  obtain ⟨_,⟨P⟩⟩ := lane H A
  obtain ⟨pt,lead,hw⟩ := W.index A hr (index_checked F G U A P) lo hi
  have B := A.peer (u:=u) (hu.trans A.third.symm) ux
  obtain ⟨_,⟨Q⟩⟩ := lane H B
  obtain ⟨_,zero,hd⟩ := D.index B hs (index_checked F G U B Q) lo hi
  have same := leader_of (H.combine_thread A.third).1 zero hw hd
  have eq := same_thread (t:=u) (u:=t) (hu.trans A.third.symm) ux (by omega)
  subst u
  have pt' := (D.index A hs (index_checked F G U A P) lo hi).1
  obtain rfl : i = j := (visit_pos F G U A pres hr pt).2.trans
    (visit_pos F G U A pres hs pt').2.symm
  cases hr.symm.trans hs
  cases pt.shape (index_entry lead) hr
  exact H.singleton hr (W.single rfl).2.choose_spec (D.single rfl).2.choose_spec

set_option maxHeartbeats 1400000 in
theorem ring_pair (F : Frame H) (G : Supply H) (U : H.Units) (A : Active c t b)
    (pres : H.Present t) (lo : 1152 ≤ n) (wr : H.X.Writes w) (wd : H.X.Writes d)
    (hr : (H.runs t)[i]? = some r) (W : Writer H w t.2.1.val n t i r)
    (nd : ¬H.X.IsInit d) (atD : H.X.In d (addr t.2.1.val n)) :
    w = d ∨ H.X.Cause w d ∨ H.X.Cause d w := by
  obtain ⟨_,⟨P⟩⟩ := lane H A
  have small := trips_small H (expected H t b) b
  obtain ⟨_,_,_,ev⟩ := W.seen
  have ok := checked F G U A P
  obtain ⟨a₁,k,pt,lim,pos,hit,v,rfl⟩ := W.past_vector A.third hr (ok.seen ev) lo small
  obtain ⟨j,s,hs,D⟩ := resident F G A (expected H t b) wd nd atD hit
  obtain ⟨_,_,_,ev'⟩ := D.seen
  obtain ⟨a₂,k',pt',lim',pos',hit',v',rfl⟩ := D.past_vector A.third hs (ok.seen ev') lo small
  obtain ⟨sent,rfl⟩ := visit_pos F G U A pres hr pt
  obtain ⟨sent',rfl⟩ := visit_pos F G U A pres hs pt'
  obtain ⟨_,_,_,X⟩ := filled U hr (History.Present.visible H pres hr)
  have wx := X.unique hr W wr
  rw [←wx] at X
  by_cases same : k' = k
  · subst k'
    obtain rfl : a₂ = a₁ := by omega
    cases hs.symm.trans hr
    exact .inl (X.unique hr D wd).symm
  by_cases equal : w = d
  · exact .inl equal
  obtain ⟨_,hj,eq⟩ := stage_offset hit
  obtain ⟨_,hj',eq'⟩ := stage_offset hit'
  have bound := (H.combine_thread A.third).1
  have gap := (ring_conflict bound bound hj hj' (eq.trans eq'.symm) same).2
  rcases gap with early|late
  · have tag : a₁ = close (expected H t b) t c p a b k - 1 := by omega
    subst a₁
    exact .inr (.inr (X.ordered_before U small (by omega) early sent hs D wd pt' pos' (Ne.symm equal)))
  obtain ⟨_,_,_,Y⟩ := filled U hs (History.Present.visible H pres hs)
  have wy := Y.unique hs D wd
  have tag : a₂ = close (expected H t b) t c p a b k' - 1 := by omega
  subst a₂
  rw [wy] at equal ⊢
  exact .inr (.inl (Y.ordered_before U small (by omega) (by omega) sent' hr W wr pt pos equal))

end Lachesis.FA4SplitContext.Combine.Shared
