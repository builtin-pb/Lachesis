import Kernels.FA4SplitContext.PrepareOrder

/-! # A first disagreement cannot come from a shuffle

At ordinal n, each witness is either in its lane's good prefix, at
the cut, or later. In the last case every event at the cut was done.
If that cut was a meeting it was strictly earlier, so its reply was
already forced. Otherwise only the three ordinary loads are in play. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {m n i j : Nat} {x : Entry (Option Nat × Loc)} {z : State}
  {r : StepOut (Option Nat × Loc)} {o : Offer} {ins : Offers}

theorem prior_meeting {es : List (Entry (Option Nat × Loc))}
    (one : ∀ x ∈ es, x.meets ≤ 1) (hl : m < meetings es) :
    ∃ j x, es[j]? = some x ∧ m ≤ meetings (es.take j) ∧ x.meets ≠ 0 := by
  induction es using List.reverseRecOn with
  | nil => simp [meetings] at hl
  | append_singleton xs x ih =>
    have bound := one x (by simp)
    have add : meetings (xs ++ [x]) = meetings xs + x.meets := by simp [meetings]
    rw [add] at hl
    by_cases h : x.meets = 0
    · obtain ⟨j,y,hy,h1,h2⟩ := ih (fun z hz => one z (List.mem_append_left _ hz)) (by omega)
      have small := (List.getElem?_eq_some_iff.mp hy).1
      exact ⟨j,y,by rwa [List.getElem?_append_left small],
        by rwa [List.take_append_of_le_length small.le],h2⟩
    exact ⟨xs.length,x,by simp,by rw [List.take_append_of_le_length le_rfl,List.take_length]; omega,h⟩

theorem done_role (P : Path H t z) (ht : t.1.val = 0) (hx : P.done[j]? = some x) :
    Role H t (meetings (P.done.take j)) x := by
  have q := plan H ht
  rw [P.script_eq] at q
  have small := (List.getElem?_eq_some_iff.mp hx).1
  have h := q.locate (j:=j) (x:=x) (by rwa [List.getElem?_append_left small])
  rwa [List.take_append_of_le_length small.le,Nat.zero_add] at h

theorem cut_role (P : Path H t z) (ht : t.1.val = 0)
    (hx : (trace t c p)[P.done.length]? = some x) :
    Role H t (meetings P.done) x := by
  have h := (plan H ht).locate hx
  simp only [P.script_eq,List.take_append_of_le_length le_rfl,List.take_length,Nat.zero_add] at h
  exact h

theorem Segment.action {es : List (Entry (Option Nat × Loc))} {u : State} {d : Nat}
    (P : Segment (S.prog.env t) u es (H.runs t) z d) (hx : P.done[j]? = some x) :
    ∃ r, (H.runs t)[P.along.pos j]? = some r ∧ P.along.pos j < P.pre.length ∧
      x.shape (u.meets + meetings (P.done.take j)) r ∧ x.reply r := by
  obtain ⟨r,hr,shape,ok⟩ := P.along.visit hx
  have small := (List.getElem?_eq_some_iff.mp hr).1
  exact ⟨r,by simpa only [P.steps_eq,List.getElem?_append_left small] using hr,small,shape,ok⟩

theorem action {es : List (Entry (Option Nat × Loc))} {d : Nat}
    (P : Segment (S.prog.env t) (S.prog.env t).start es (H.runs t) z d)
    (hx : P.done[j]? = some x) :
    ∃ r, (H.runs t)[P.along.pos j]? = some r ∧ P.along.pos j < P.pre.length ∧
      x.shape (meetings (P.done.take j)) r ∧ x.reply r := by
  simpa only [show (S.prog.env t).start.meets = 0 from rfl,Nat.zero_add] using P.action hx

theorem count_le (P : Path H t z) (ht : t.1.val = 0) {k b}
    (hit : ownAt H.runs t i k b = some (.meet (place m) o ins))
    (later : P.pre.length ≤ i) : meetings P.done ≤ m := by
  by_contra! bad
  have one : ∀ x ∈ P.done, x.meets ≤ 1 := by
    intro x hx
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hx
    exact (done_role P ht hj).one
  obtain ⟨j,x,hx,le,ne⟩ := prior_meeting one bad
  obtain ⟨r,hr,lt,shape,_⟩ := action P hx
  obtain ⟨input,first,_⟩ := ((done_role P ht hx).speaks ne shape).1
  rw [meeting H ht] at first
  have sent := ordered H (t:=t) (i:=P.along.pos j) (k:=0) (b:=0)
    (m:=meetings (P.done.take j)) (o:=⟨site (meetings (P.done.take j)),operand c (meetings (P.done.take j)) (S.prog.env t).lane⟩)
    (ins:=input) (by rw [ownAt,hr]; exact first) hit (lt.trans_le later)
  exact le.not_gt sent

theorem head_cut (P : Path H t z) (ht : t.1.val = 0)
    (later : P.pre.length ≤ i) (hr : (H.runs t)[i]? = some r) :
    ∃ x q, Role H t (meetings P.done) x ∧ (H.runs t)[P.pre.length]? = some q ∧
      x.shape (meetings P.done) q ∧ ¬x.reply q := by
  have h : P.post ≠ [] := by
    intro eq
    have lt := (List.getElem?_eq_some_iff.mp hr).1
    rw [P.steps_eq,eq,List.append_nil] at lt
    omega
  obtain ⟨x,q,hx,hq,shape,no⟩ := P.cut h
  rw [show (S.prog.env t).start.meets = 0 from rfl,Nat.zero_add] at shape
  exact ⟨x,q,cut_role P ht hx,hq,shape,no⟩

theorem selected (F : Frame H) (inputs : Inputs H m) :
    Selected H m (site m) (operand c m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t ht i k j o ins hit seen
    obtain ⟨z,⟨P⟩⟩ := path H ht
    obtain ⟨r,hr,hh⟩ := Option.bind_eq_some_iff.mp (id hit)
    have mem : Ev.meet (place m) o ins ∈ r.own.flatten := by
      obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hh
      exact List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
    rcases lt_or_ge i P.pre.length with lt | le
    · have pre : P.pre[i]? = some r := by
        rw [P.steps_eq,List.getElem?_append_left lt] at hr
        exact hr
      obtain ⟨j,x,hx,rfl⟩ := P.along.cover pre (by rintro rfl; simp at mem)
      obtain ⟨q,hq,_,shape,_⟩ := action P hx
      cases Option.some.inj (hq.symm.trans hr)
      obtain ⟨rfl,eq⟩ := (done_role P ht hx).identify ht shape mem
      exact eq
    obtain ⟨x,q,role,hq,shape,bad⟩ := head_cut P ht le hr
    rcases le.eq_or_lt with rfl|lt
    · cases Option.some.inj (hq.symm.trans hr)
      obtain ⟨rfl,eq⟩ := role.identify ht shape mem
      exact eq
    obtain ⟨e,stage,y,ev⟩ := seen
    have vis := H.visible_before ev lt hq
    have count := count_le P ht hit le
    exfalso
    apply bad
    by_cases quiet : x.meets = 0
    · cases role with
      | plain _ _ forced => exact forced (inputs.mono count) hq shape vis
      | shfl eq | bar eq => rw [eq] at quiet; contradiction
    obtain ⟨input,first,_⟩ := (role.speaks quiet shape).1
    rw [meeting H ht] at first
    have before := ordered H (t:=t) (i:=P.pre.length) (k:=0) (b:=0)
      (m:=meetings P.done) (o:=⟨site (meetings P.done),operand c (meetings P.done) (S.prog.env t).lane⟩)
      (ins:=input) (by rw [ownAt,hq]; exact first) hit lt
    exact role.answer ht F (inputs.mono count) (ih _ before (inputs.mono count)) hq shape vis

end Lachesis.FA4SplitContext.Prepare
