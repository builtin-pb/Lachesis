import Kernels.FA4SplitContext.CScanSites
import Kernels.FA4SplitContext.CombinePath
import Kernels.FA4SplitContext.CombineReply

/-! # Locating a combine prefix meeting in an arbitrary issued trace

Any suffix is allowed after departure from the simulation. An observed
meeting with ordinal m still occurs no later than the corresponding
simulated meeting, if the latter ran. Otherwise the departure itself
is before or at that meeting.
-/

namespace Lachesis.FA4SplitContext.CScan
open Front Flow Prepare

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {b m n i j stop d : Nat} {x : Entry (Option Nat × Loc)} {z : State}
  {r : StepOut (Option Nat × Loc)} {o : Offer} {ins : Offers}
  {es xs : List (Entry (Option Nat × Loc))}

theorem Role.one (R : Role H t b m x) : x.meets ≤ 1 := by
  cases R with
  | plain hz => rw [hz]; decide
  | shfl eq => rw [eq]; exact le_rfl

theorem Role.speaks (R : Role H t b m x) (hx : x.meets ≠ 0)
    (shape : x.shape m r) :
    Report (S.prog.env t) m (site b m) (operand c b m) r ∧
      x.reply r = heard (site b m) (operand c b m) r := by
  cases R with
  | plain hz => contradiction
  | shfl eq =>
    subst x
    exact ⟨reported shape,rfl⟩

theorem Role.identify (R : Role H t b m x)
    (shape : x.shape m r) (hit : Ev.meet ((S.prog.env t).meet full n) o ins ∈ r.own.flatten) :
    n = m ∧ o = ⟨site b m,operand c b m (S.prog.env t).lane⟩ := by
  cases R with
  | plain _ quiet => exact (quiet _ shape _ _ _ hit).elim
  | shfl eq =>
    subst x
    obtain ⟨s,u,hs,hm,h⟩ := shape
    rcases h with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;>
      simp [StepOut.fail,syncEvs,meetEv,hs,hm,History.meet] at hit <;>
      exact ⟨hit.1,hit.2.1⟩

theorem Script.limit (q : Script H t b stop m es) (hx : es[j]? = some x) :
    m + meetings (es.take j) + x.meets ≤ stop := by
  induction q generalizing j with
  | nil => simp at hx
  | @step m y ys role rest ih =>
    cases j with
    | zero =>
      cases Option.some.inj hx
      have e := rest.total
      simp only [List.take_zero,meetings,List.map_nil,List.sum_nil,Nat.add_zero]
      exact e ▸ Nat.le_add_right _ _
    | succ j =>
      simpa [meetings,Nat.add_assoc] using ih (j:=j) hx

theorem prefix_point (P : Combine.Path H t xs z d) (pref : es <+: xs)
    (plan : Script H t b stop 0 es) (lt : j < es.length)
    (hx : xs[j]? = some x) :
    Role H t b (meetings (xs.take j)) x ∧ meetings (xs.take j) + x.meets ≤ stop := by
  obtain ⟨ys,e⟩ := pref
  rw [← e,List.getElem?_append_left lt] at hx
  rw [← e,List.take_append_of_le_length lt.le]
  simpa only [Nat.zero_add] using And.intro (plan.locate hx) (plan.limit hx)

theorem completed (P : Combine.Path H t xs z d) (pref : es <+: xs)
    (plan : Script H t b stop 0 es) (lt : j < es.length)
    (hx : P.done[j]? = some x) :
    Role H t b (meetings (P.done.take j)) x := by
  have small := (List.getElem?_eq_some_iff.mp hx).1
  have full : xs[j]? = some x := by rwa [P.script_eq,List.getElem?_append_left small]
  have role := (prefix_point P pref plan lt full).1
  rwa [P.script_eq,List.take_append_of_le_length small.le] at role

theorem cut (P : Combine.Path H t xs z d) (pref : es <+: xs)
    (plan : Script H t b stop 0 es) (lt : P.done.length < es.length) (post : P.post ≠ []) :
    ∃ x q, Role H t b (meetings P.done) x ∧ meetings P.done + x.meets ≤ stop ∧
      (H.runs t)[P.pre.length]? = some q ∧ x.shape (meetings P.done) q ∧ ¬x.reply q := by
  obtain ⟨x,q,hx,hq,shape,bad⟩ := P.cut post
  have point := prefix_point P pref plan lt hx
  simp only [P.script_eq,List.take_append_of_le_length le_rfl,List.take_length] at point
  rw [show (S.prog.env t).start.meets = 0 from rfl,Nat.zero_add] at shape
  exact ⟨x,q,point.1,point.2,hq,shape,bad⟩

set_option maxHeartbeats 1350000 in
theorem locate_offer (P : Combine.Path H t xs z d) (pref : es <+: xs)
    (plan : Script H t b stop 0 es) (early : m < stop) {k l : Nat}
    (hit : ownAt H.runs t i k l = some (.meet ((S.prog.env t).meet full m) o ins)) :
    o = ⟨site b m,operand c b m (S.prog.env t).lane⟩ ∨
      (P.done.length < es.length ∧ P.pre.length < i ∧ P.post ≠ []) := by
  obtain ⟨r,hr,hh⟩ := Option.bind_eq_some_iff.mp (id hit)
  have mem : Ev.meet ((S.prog.env t).meet full m) o ins ∈ r.own.flatten := by
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hh
    exact List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
  have total : meetings es = stop := by simpa using plan.total
  have one : ∀ x ∈ es, x.meets ≤ 1 := by
    intro x h
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp h
    exact (plan.locate hj).one
  obtain ⟨j,x,hx,le,ne⟩ := prior_meeting one (early.trans_eq total.symm)
  have jlt := (List.getElem?_eq_some_iff.mp hx).1
  have earlier (ran : j < P.done.length) : i ≤ P.along.pos j ∧ i < P.pre.length := by
    have hx' : P.done[j]? = some x := by
      obtain ⟨ys,e⟩ := pref
      have eq : xs[j]? = some x := by rwa [← e,List.getElem?_append_left jlt]
      rwa [P.script_eq,List.getElem?_append_left ran] at eq
    obtain ⟨q,hq,lt,shape,_⟩ := action P hx'
    obtain ⟨input,first,_⟩ := ((completed P pref plan jlt hx').speaks ne shape).1
    have same : es.take j = P.done.take j := by
      obtain ⟨ys,e⟩ := pref
      have eq := congrArg (List.take j) (e.trans P.script_eq)
      rwa [List.take_append_of_le_length jlt.le,List.take_append_of_le_length ran.le] at eq
    rw [same] at le
    have small : i ≤ P.along.pos j := by
      by_contra! later
      have sent := Combine.ordered H (t:=t) (i:=P.along.pos j) (k:=0) (b:=0)
        (m:=meetings (P.done.take j))
        (o:=⟨site b (meetings (P.done.take j)),operand c b (meetings (P.done.take j)) (S.prog.env t).lane⟩)
        (ins:=input) (by rw [ownAt,hq]; exact first) hit later
      exact le.not_gt sent
    exact ⟨small,small.trans_lt lt⟩
  rcases lt_or_ge i P.pre.length with lt | ge
  · have pre : P.pre[i]? = some r := by rwa [P.steps_eq,List.getElem?_append_left lt] at hr
    obtain ⟨k,y,hy,rfl⟩ := P.along.cover pre (by rintro rfl; simp at mem)
    have kle : k ≤ j := by
      by_cases ran : j < P.done.length
      · exact P.along.strict.le_iff_le.mp (earlier ran).1
      exact (List.getElem?_eq_some_iff.mp hy).1.le.trans (le_of_not_gt ran)
    obtain ⟨q,hq,_,shape,_⟩ := action P hy
    cases Option.some.inj (hq.symm.trans hr)
    obtain ⟨rfl,eq⟩ := (completed P pref plan (kle.trans_lt jlt) hy).identify shape mem
    exact .inl eq
  have small : P.done.length < es.length :=
    lt_of_le_of_lt (le_of_not_gt fun ran => ge.not_gt (earlier ran).2) jlt
  have post : P.post ≠ [] := by
    intro eq
    have lt := (List.getElem?_eq_some_iff.mp hr).1
    rw [P.steps_eq,eq,List.append_nil] at lt
    omega
  rcases ge.eq_or_lt with rfl|lt
  · obtain ⟨_,_,role,_,hq,shape,_⟩ := cut P pref plan small post
    cases Option.some.inj (hq.symm.trans hr)
    obtain ⟨rfl,eq⟩ := role.identify shape mem
    exact .inl eq
  exact .inr ⟨small,lt,post⟩

end Lachesis.FA4SplitContext.CScan

#print axioms Lachesis.FA4SplitContext.CScan.locate_offer
