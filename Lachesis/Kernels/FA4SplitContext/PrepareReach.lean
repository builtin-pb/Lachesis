import Kernels.FA4SplitContext.PrepareAddress

/-! # Every visible scheduler event respects its address script -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {m i j : Nat} {x : Entry (Option Nat × Loc)} {z : State}
  {r : StepOut (Option Nat × Loc)} {o : Offer} {ins : Offers}

abbrev OpenPath (H : History c S p f a) (t : S.Thread) (z : State) :=
  Segment (S.prog.env t) (S.prog.env t).start (openTrace t c p) (H.runs t) z 118

theorem openPath (H : History c S p f a) (ht : t.1.val = 0) : ∃ z, Nonempty (OpenPath H t z) := by
  obtain ⟨z,hi⟩ := H.issued.1 t
  exact ⟨z,segment (simulate_any H ht) hi⟩

theorem open_cut (F : Frame H) (ht : t.1.val = 0) (P : OpenPath H t z)
    (ne : P.post ≠ []) :
    ∃ x r, x ∈ openTrace t c p ∧ Recognized H t (meetings P.done) x ∧
      (H.runs t)[P.pre.length]? = some r ∧ x.shape (meetings P.done) r ∧ ¬x.reply r := by
  obtain ⟨x,r,hx,hr,shape,no⟩ := P.cut ne
  have role := ready F ht hx
  simp only [P.script_eq,List.take_append_of_le_length le_rfl,List.take_length,Nat.zero_add] at role
  rw [show (S.prog.env t).start.meets = 0 from rfl,Nat.zero_add] at shape
  exact ⟨x,r,List.mem_of_getElem? hx,role,hr,shape,no⟩

theorem open_action (F : Frame H) (ht : t.1.val = 0) (P : OpenPath H t z)
    (at_ : (H.runs t)[i]? = some r) (effect : r ≠ ⟨[],[]⟩) (le : i ≤ P.pre.length) :
    ∃ m x, x ∈ openTrace t c p ∧ Recognized H t m x ∧ x.shape m r := by
  rcases le.eq_or_lt with rfl|lt
  · have ne : P.post ≠ [] := by
      intro eq
      simp only [P.steps_eq,eq,List.append_nil,List.getElem?_eq_none (Nat.le_refl _)] at at_
      contradiction
    obtain ⟨x,w,hx,role,hw,shape,_⟩ := open_cut F ht P ne
    cases Option.some.inj (hw.symm.trans at_)
    exact ⟨_,_,hx,role,shape⟩
  have pre : P.pre[i]? = some r := by
    rw [P.steps_eq,List.getElem?_append_left lt] at at_
    exact at_
  obtain ⟨j,x,hx,rfl⟩ := P.along.cover pre effect
  obtain ⟨w,hw,_,shape,_⟩ := action P hx
  cases Option.some.inj (hw.symm.trans at_)
  have small := (List.getElem?_eq_some_iff.mp hx).1
  have hx' : (openTrace t c p)[j]? = some x := by
    rw [P.script_eq,List.getElem?_append_left small]
    exact hx
  have role := ready F ht hx'
  rw [P.script_eq,List.take_append_of_le_length small.le,Nat.zero_add] at role
  exact ⟨_,x,List.mem_of_getElem? hx',role,shape⟩

theorem open_later (F : Frame H) (ht : t.1.val = 0) (P : OpenPath H t z)
    {e : H.E} {k y} (ev : H.X.ev e = .own t (t,i) k y) (later : P.pre.length < i) :
    ∃ r, (H.runs t)[P.pre.length]? = some r ∧
      (barrier (S.prog.env t) 88).shape 10 r ∧ ¬(barrier (S.prog.env t) 88).reply r ∧
      H.Visible t P.pre.length r := by
  obtain ⟨_,_,eq,at_⟩ := H.own ev
  cases eq
  obtain ⟨r,hr,_⟩ := Option.bind_eq_some_iff.mp at_
  have ne : P.post ≠ [] := by
    intro bad
    have small := (List.getElem?_eq_some_iff.mp hr).1
    rw [P.steps_eq,bad,List.append_nil] at small
    omega
  obtain ⟨x,w,_,role,hw,shape,no⟩ := open_cut F ht P ne
  have vis := H.visible_before ev later hw
  rcases role with ⟨forced,_⟩ | ⟨eq,rfl⟩
  · exact (no (forced hw shape vis)).elim
  rw [eq] at shape
  exact ⟨_,hw,shape,no,vis⟩

theorem address_selector (F : Frame H) : Selected H 10 88 (fun _ => 0) := by
  intro t ht i k j o ins hit seen
  obtain ⟨z,⟨P⟩⟩ := openPath H ht
  obtain ⟨r,hr,hh⟩ := Option.bind_eq_some_iff.mp (id hit)
  have mem : Ev.meet (place 10) o ins ∈ r.own.flatten := by
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hh
    exact List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
  rcases le_or_gt i P.pre.length with le|lt
  · obtain ⟨m,x,_,role,shape⟩ := open_action F ht P hr (by rintro rfl; simp at mem) le
    rcases role with ⟨_,no⟩ | ⟨rfl,rfl⟩
    · exact (no _ shape _ _ mem).elim
    have R : Role H t 10 (barrier (S.prog.env t) 88) := .bar rfl rfl
    exact (R.identify ht shape mem).2
  obtain ⟨e,stage,y,ev⟩ := seen
  obtain ⟨w,hw,shape,_,_⟩ := open_later F ht P ev lt
  obtain ⟨input,first,_⟩ := reported_bar shape
  rw [meeting H ht] at first
  have before := ordered H (t:=t) (i:=P.pre.length) (k:=0) (b:=0)
    (m:=10) (o:=⟨88,0⟩) (ins:=input) (by rw [ownAt,hw]; exact first) hit lt
  exact (Nat.lt_irrefl _ before).elim

theorem reaches (F : Frame H) (ht : t.1.val = 0) {e : H.E} {k y}
    (ev : H.X.ev e = .own t (t,i) k y) (at_ : (H.runs t)[i]? = some r) :
    ∃ m x, x ∈ openTrace t c p ∧ x.shape m r := by
  obtain ⟨z,⟨P⟩⟩ := openPath H ht
  have effect : r ≠ ⟨[],[]⟩ := by
    obtain ⟨_,_,eq,ha⟩ := H.own ev
    cases eq
    rintro rfl
    simp [ownAt,at_] at ha
  rcases le_or_gt i P.pre.length with le|lt
  · obtain ⟨m,x,hx,_,shape⟩ := open_action F ht P at_ effect le
    exact ⟨m,x,hx,shape⟩
  obtain ⟨w,hw,shape,no,vis⟩ := open_later F ht P ev lt
  exact (no (reply F ht (address_selector F) hw (reported_bar shape) vis)).elim

end Lachesis.FA4SplitContext.Prepare
