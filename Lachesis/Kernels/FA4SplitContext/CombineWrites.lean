import Kernels.FA4SplitContext.CombineCertificate

/-! # A CTA byte is written only by an active block

The first 1024 bytes admit at most two writes. The initial writers
are distinguished by the transpose address. For every replacement
we already have its ordering with all earlier fills. -/

namespace Lachesis.FA4SplitContext.Combine.Shared
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {t u : S.Thread} {p f a : Launched}
  {H : History c S p f a} {i j b x n : Nat} {z : State} {w d : H.E} {r : Record}
  {P : Lane H t b z}

theorem Writer.active (W : Writer H w x n t i r)
    (F : Frame H) (G : Supply H) (U : H.Units) (ht : t.1.val = 2)
    (hr : (H.runs t)[i]? = some r) : ∃ b, Active c t b := by
  obtain ⟨_,_,R⟩ := route H ht
  cases R with
  | active A => exact ⟨_,A⟩
  | pad _ ended =>
    obtain ⟨_,⟨Q⟩⟩ := idle H ht ended
    obtain ⟨_,_,_,ev⟩ := W.seen
    have cert := (Route.pad ht ended).certify F G U Q
    obtain ⟨_,x,hx,shape⟩ := shape_at Q (cert.seen ev) hr W.event
    have mem := List.mem_of_getElem? hx
    have cold := back_quiet x mem shape
    cases W with
    | own _ hit wr at_ => exact (cold.own _ hit wr _ _ at_).elim
    | unit _ _ hit =>
      obtain ⟨_,_,_,_,bad⟩ := CScan.back_perm (P:=fun _ _ => False)
        x mem shape (by intro eq; simp [eq] at hit)
      exact bad.elim

theorem visit_pos (F : Frame H) (G : Supply H) (U : H.Units) (A : Active c t b)
    (pres : H.Present t) (hr : (H.runs t)[i]? = some r) (pt : Point P i j) :
    j < P.done.length ∧ i = P.along.pos j := by
  rcases pt with done|⟨_,rfl⟩
  · exact done
  simp [P.steps_eq,(checked F G U A P).clear pres] at hr

theorem Writer.initial (W : Writer H w x n t i r)
    (F : Frame H) (G : Supply H) (A : Active c t b) (P : Lane H t b z)
    (hr : (H.runs t)[i]? = some r) (small : n < 1024) (old : H.barIndex t i = 0) :
    Point P i (CScan.front t c p a b).length ∧ addr x n ∈ localBytes t (4*slot t.2.2.val) 4 := by
  rcases W.position A hr (log_checked A P F G) with yes|⟨lt,gt,_⟩|index|⟨_,ring⟩
  · exact yes
  · exact ((after_first A.third lt gt).ne' old).elim
  · exact (small.not_ge (index_above index)).elim
  have := ring_above ring
  omega

theorem Writer.replaced (W : Writer H w t.2.1.val n t i r)
    (F : Frame H) (G : Supply H) (U : H.Units) (A : Active c t b) (pres : H.Present t)
    (hr : (H.runs t)[i]? = some r) (small : n < 1024) (late : 0 < H.barIndex t i)
    (wr : H.X.Writes d) (ni : ¬H.X.IsInit d) (hit : H.X.In d (addr t.2.1.val n)) :
    d = w ∨ H.X.Cause d w := by
  obtain ⟨_,⟨Q⟩⟩ := lane H A
  rcases W.post A.third hr late (index_checked F G U A Q) with ⟨pt,byte⟩|⟨_,_,index⟩|⟨_,ring⟩
  · obtain ⟨lt,rfl⟩ := visit_pos F G U A pres hr pt
    obtain ⟨_,_,rfl⟩ := pt.shape weight_entry hr
    obtain ⟨_,_,ev⟩ := W.single rfl
    obtain ⟨w',ev'⟩ := History.Present.visible H pres hr (k:=0) (j:=0) rfl
    obtain rfl := H.singleton hr ev ev'
    exact (replacement F G U A Q lt ev' byte wr ni hit).imp_right And.left
  · exact (small.not_ge (index_above index)).elim
  have := ring_above ring
  omega

theorem old_pair (F : Frame H) (G : Supply H) (U : H.Units) (A : Active c t b)
    (pres : H.Present t) (small : n < 1024) (wr : H.X.Writes w) (wd : H.X.Writes d)
    (hr : (H.runs t)[i]? = some r) (W : Writer H w t.2.1.val n t i r)
    (old : H.barIndex t i = 0) (hu : u.1.val = 2) (ux : u.2.1.val = t.2.1.val)
    {s} (hs : (H.runs u)[j]? = some s) (D : Writer H d t.2.1.val n u j s)
    (old' : H.barIndex u j = 0) : w = d := by
  obtain ⟨_,⟨P⟩⟩ := lane H A
  obtain ⟨pt,hw⟩ := W.initial F G A P hr small old
  have B := A.peer (u:=u) (hu.trans A.third.symm) ux
  obtain ⟨_,⟨Q⟩⟩ := lane H B
  have var := (D.initial F G B Q hs small old').2
  have same := byte_eq var hw (H.combine_thread hu).1 (H.combine_thread A.third).1
  have eq := same_thread (t:=u) (u:=t) (hu.trans A.third.symm) ux same
  subst u
  have pt' := (D.initial F G A P hs small old').1
  obtain rfl : i = j := ((visit_pos F G U A pres hr pt).2).trans
    (visit_pos F G U A pres hs pt').2.symm
  cases hr.symm.trans hs
  have shape := pt.shape log_index hr
  unfold initialLog logs at shape
  split at shape
  · obtain ⟨_,rfl⟩ := shape
    obtain ⟨_,_,_,fill⟩ := filled U hr (History.Present.visible H pres hr)
    exact (fill.unique hr W wr).trans (fill.unique hr D wd).symm
  cases shape
  exact H.singleton hr (W.single rfl).2.choose_spec (D.single rfl).2.choose_spec

end Lachesis.FA4SplitContext.Combine.Shared
