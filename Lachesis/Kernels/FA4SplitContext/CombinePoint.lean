import Kernels.FA4SplitContext.CScanPast
import Kernels.FA4SplitContext.CombineSupply

/-! # Prefixes of a combine thread

Before a later event can appear in the graph, every earlier record is
visible. 'Checked' expresses the absence of a visible disagreement
before an index in the script, including indices in the unrolled loop.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare

variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k n l : Nat} {z : State}
  {es : List (Entry (Option Nat × Loc))} {x : Entry (Option Nat × Loc)}
  {r : StepOut (Option Nat × Loc)}
  {P : Path H t es z n}

def Checked (P : Path H t es z n) (j : Nat) : Prop :=
  ∀ ⦃r⦄, (H.runs t)[P.pre.length]? = some r → H.Visible t P.pre.length r →
    j ≤ P.done.length

def Point (P : Path H t es z n) (i j : Nat) :=
  (j < P.done.length ∧ i = P.along.pos j) ∨ (j = P.done.length ∧ i = P.pre.length)

theorem ran (P : Path H t es z n) (lt : j < P.done.length) (hx : es[j]? = some x) :
    ∃ r, (H.runs t)[P.along.pos j]? = some r ∧ P.along.pos j < P.pre.length ∧
      x.shape (meetings (es.take j)) r ∧ x.reply r := by
  rw [P.script_eq,List.getElem?_append_left lt] at hx
  have eq : es.take j = P.done.take j := (congrArg (List.take j) P.script_eq).trans (List.take_append_of_le_length lt.le)
  rw [eq]
  exact action P hx

theorem Point.prior (h : Point P i j) (lt : k < j) (hx : es[k]? = some x) :
    P.along.pos k < i ∧ ∃ r, (H.runs t)[P.along.pos k]? = some r ∧
      x.shape (meetings (es.take k)) r ∧ x.reply r := by
  obtain ⟨r,hr,small,shape,ok⟩ := ran P (by unfold Point at h; omega : k < P.done.length) hx
  refine ⟨?_,r,hr,shape,ok⟩
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact P.along.strict lt
  exact small

theorem Point.upper (h : Point P i j) : i ≤ P.pre.length := by
  rcases h with ⟨lt,rfl⟩|⟨_,rfl⟩
  · obtain ⟨_,_,small,_⟩ := action P (List.getElem?_eq_getElem lt)
    exact small.le
  exact le_rfl

theorem Point.order (h : Point P i j) (g : Point P k l) : i < k ↔ j < l := by
  have a := h.upper
  have b := g.upper
  rcases h with ⟨lt,rfl⟩|⟨rfl,rfl⟩ <;> rcases g with ⟨lt',rfl⟩|⟨rfl,rfl⟩
  · exact P.along.strict.lt_iff_lt
  · obtain ⟨_,_,small,_⟩ := action P (List.getElem?_eq_getElem lt)
    exact iff_of_true small lt
  · exact iff_of_false b.not_gt lt'.not_gt
  · simp

theorem at_point (P : Path H t es z n) (le : i ≤ P.pre.length)
    (hr : (H.runs t)[i]? = some r) (event : r ≠ ⟨[],[]⟩) :
    ∃ j x, Point P i j ∧ es[j]? = some x ∧ x.shape (meetings (es.take j)) r := by
  rcases le.eq_or_lt with rfl|lt
  · have post : P.post ≠ [] := by
      intro eq
      simp [P.steps_eq,eq] at hr
    obtain ⟨x,q,hx,hq,shape,bad⟩ := P.cut post
    cases Option.some.inj (hq.symm.trans hr)
    refine ⟨_,_,.inr ⟨rfl,rfl⟩,hx,?_⟩
    simp only [P.script_eq,List.take_append_of_le_length le_rfl,List.take_length]
    simpa only [show (S.prog.env t).start.meets = 0 from rfl,Nat.zero_add] using shape
  have pre : P.pre[i]? = some r := by rwa [P.steps_eq,List.getElem?_append_left lt] at hr
  obtain ⟨j,x,hx,rfl⟩ := P.along.cover pre event
  obtain ⟨q,hq,_,shape,_⟩ := action P hx
  cases Option.some.inj (hq.symm.trans hr)
  have small := (List.getElem?_eq_some_iff.mp hx).1
  refine ⟨j,x,.inl ⟨small,rfl⟩,?_,?_⟩
  · rwa [P.script_eq,List.getElem?_append_left small]
  rwa [P.script_eq,List.take_append_of_le_length small.le]

theorem Checked.later (h : Checked P j) {e : H.E} {k x}
    (event : H.X.ev e = .own t (t,i) k x) (lt : P.pre.length < i) : j ≤ P.done.length := by
  have hi := H.own event
  obtain ⟨_,_,eq,raw⟩ := hi
  cases eq
  obtain ⟨_,hr,_⟩ := Option.bind_eq_some_iff.mp raw
  have small := lt.trans (List.getElem?_eq_some_iff.mp hr).1
  exact h (List.getElem?_eq_getElem small) (H.visible_before event lt (List.getElem?_eq_getElem small))

theorem Checked.advance (h : Checked P j)
    (force : ∀ ⦃k⦄, j ≤ k → k < l → ∀ ⦃x⦄, es[k]? = some x →
      ∀ ⦃i r⦄, Point P i k → (H.runs t)[i]? = some r → x.shape (meetings (es.take k)) r →
      H.Visible t i r → x.reply r) : Checked P l := by
  intro r hr vis
  by_contra! lt
  have post : P.post ≠ [] := by
    intro eq
    simp [P.steps_eq,eq] at hr
  obtain ⟨x,q,hx,hq,shape,bad⟩ := P.cut post
  cases Option.some.inj (hq.symm.trans hr)
  apply bad
  apply force (h hr vis) lt hx (.inr ⟨rfl,rfl⟩) hr _ vis
  simp only [P.script_eq,List.take_append_of_le_length le_rfl,List.take_length]
  simpa only [show (S.prog.env t).start.meets = 0 from rfl,Nat.zero_add] using shape

theorem Checked.next (h : Checked P j) (hx : es[j]? = some x)
    (force : ∀ ⦃i r⦄, Point P i j → (H.runs t)[i]? = some r →
      x.shape (meetings (es.take j)) r → H.Visible t i r → x.reply r) : Checked P (j+1) := by
  apply h.advance
  intro k lo hi y hy
  obtain rfl : j = k := by omega
  cases Option.some.inj (hx.symm.trans hy)
  exact force

theorem Point.shape (h : Point P i j) (hx : es[j]? = some x)
    (hr : (H.runs t)[i]? = some r) : x.shape (meetings (es.take j)) r := by
  rcases h with ⟨lt,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨q,hq,_,shape,_⟩ := ran P lt hx
    cases Option.some.inj (hq.symm.trans hr)
    exact shape
  have post : P.post ≠ [] := by
    intro eq
    simp [P.steps_eq,eq] at hr
  obtain ⟨y,q,hy,hq,shape,_⟩ := P.cut post
  cases Option.some.inj (hx.symm.trans hy)
  cases Option.some.inj (hq.symm.trans hr)
  simp only [P.script_eq,List.take_append_of_le_length le_rfl,List.take_length]
  simpa only [show (S.prog.env t).start.meets = 0 from rfl,Nat.zero_add] using shape

end Lachesis.FA4SplitContext.Combine
