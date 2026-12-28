import Kernels.FA4SplitContext.SoftNumber
import Kernels.FA4SplitContext.CombineRun

/-! # Singleton stages in a checked prefix -/

namespace Lachesis.FA4SplitContext.Soft.Link
open Front Flow Prepare Combine Exec
open Dispatch (Location Record)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {es : List (Entry Location)} {z : State}
  {n i j k l : Nat} {x : Entry Location} {r : Record} {P : Path H t es z n}
  {e w : H.E} {y : Ev Location} {op : Op Empty .thread} {fp : List Location}

theorem single_raw (hr : (H.runs t)[i]? = some r)
    (one : r.own[k]? = some [.acc ⟨fp,op⟩]) :
    ownAt H.runs t i k 0 = some (.acc ⟨fp,op⟩) := by
  simp [ownAt,hr,one]

theorem present_stage (present : H.Present t) (hr : (H.runs t)[i]? = some r)
    (one : r.own[k]? = some [.acc ⟨fp,op⟩]) : ∃ b, Stage H t i k fp op b := by
  obtain ⟨b,hb⟩ := present (single_raw hr one)
  exact ⟨b,hb,by simp [hr,one]⟩

theorem earlier_stage (ev : H.X.ev e = .own t (t,j) l y)
    (lt : i < j ∨ i = j ∧ k < l) (hr : (H.runs t)[i]? = some r)
    (one : r.own[k]? = some [.acc ⟨fp,op⟩]) : ∃ b, Stage H t i k fp op b := by
  obtain ⟨b,hb⟩ := H.earlier ev lt (single_raw hr one)
  exact ⟨b,hb,by simp [hr,one]⟩

theorem earlier_wait {cond v} (ev : H.X.ev e = .own t (t,j) l y)
    (lt : i < j) (q : Stage H t i k fp (.read (.strong .acquire .cta) (.wait cond) v) w) :
    H.X.Before w e :=
  .single (.inl (.inl ⟨.inl (by rw [Exec.blocks,acc?,q.event]; rfl),
    H.po q.event ev (.inl lt),.inl (by rw [acq,acc?,q.event]; rfl)⟩))

theorem at_record (ok : Checked P es.length)
    (ev : H.X.ev e = .own t (t,i) k y) (hr : (H.runs t)[i]? = some r)
    (nonempty : r ≠ ⟨[],[]⟩) :
    ∃ d x, Point P i d ∧ es[d]? = some x ∧ x.shape (meetings (es.take d)) r :=
  at_point P (ok.seen ev) hr nonempty

theorem Stage.at_record (h : Stage H t i k fp op e) (ok : Checked P es.length) :
    ∃ d x r, Point P i d ∧ es[d]? = some x ∧ (H.runs t)[i]? = some r ∧
      x.shape (meetings (es.take d)) r ∧ r.own[k]? = some [.acc ⟨fp,op⟩] := by
  obtain ⟨r,hr,one⟩ := Option.bind_eq_some_iff.mp h.single
  obtain ⟨d,x,pt,hx,sh⟩ := Link.at_record ok h.event hr (by rintro rfl; simp at one)
  exact ⟨d,x,r,pt,hx,hr,sh,one⟩

theorem Stage.at_position {place : Nat → Nat} {m : Nat}
    (h : Stage H t i k fp op e) (idx : indexed k op = true)
    (ok : Checked P es.length) (N : Numbers es k fp place l)
    (number : sequence H t k fp i=m) : m<l ∧ Point P i (place m) := by
  obtain ⟨d,x,r,pt,hx,hr,sh,one⟩ := h.at_record ok
  obtain ⟨j,hj,rfl⟩ := N.only hx sh (by simp [mark,one,idx])
  have eq := (N.number hj pt).symm.trans number
  rw [← eq]
  exact ⟨hj,pt⟩

end Lachesis.FA4SplitContext.Soft.Link

#print axioms Lachesis.FA4SplitContext.Soft.Link.Stage.at_position
