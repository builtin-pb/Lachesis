import Kernels.FA4SplitContext.PrepareStages

/-! # The exact simulation covers every event through the second barrier

A first disagreement in a visible record has to be the read of the
shared word. The address simulation places this read after barrier 88.
Thus neither its value nor any count is a premise on the publication
of the shared word. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j m n pc k : Nat} {z z' : State}
  {r : StepOut (Option Nat × Loc)} {v : Val} {x : Entry (Option Nat × Loc)}

private theorem mismatch (F : Frame H) (ht : t.1.val = 0)
    (hx : x ∈ trace t c p) (num : x.meets = 0) (at_ : (H.runs t)[i]? = some r)
    (shape : x.shape m r) (vis : H.Visible t i r) (bad : ¬x.reply r) :
    x = read 89 scratch c.work := by
  rcases List.mem_append.mp hx with par | hx
  · exact (bad (forced_parameters H ht _ par at_ shape vis)).elim
  simp only [afterParams,throughIndex,fromQ,fromK,results,rounds,ending,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at hx
  rcases hx with h | h | h | h | h | h | h | h | h | h |
    (h|h|h|h|h) | h | h | h | h <;>
    try (subst x; first | exact (Nat.one_ne_zero num).elim | exact (bad trivial).elim | rfl)
  all_goals first
    | unfold zeros at h; split at h <;> simp at h; subst x; exact (bad trivial).elim
    | unfold increments at h; split at h <;> simp at h; subst x; exact (bad trivial).elim
    | unfold publication at h; split at h <;> simp at h <;> first
      | subst x; exact (bad trivial).elim
      | rcases h with rfl|rfl|rfl <;> exact (bad trivial).elim
    | skip
  · unfold fetch at h
    split at h <;> simp at h
    next live => subst x; exact (bad ((prefixes F).q (by decide) t ht live at_ shape vis)).elim
  · unfold fetch at h
    split at h <;> simp at h
    next live => subst x; exact (bad ((prefixes F).k (by decide) t ht live at_ shape vis)).elim

theorem first_bad (F : Frame H) (ht : t.1.val = 0) (Q : Path H t z)
    (at_ : (H.runs t)[i]? = some r)
    {e : H.E} {y} (ev : H.X.ev e = .own t (t,i) k y) (later : Q.pre.length < i) :
    ∃ v, (H.runs t)[Q.pre.length]? = some ⟨[[.acc ⟨scratch,.read .weak .ret v⟩]],[]⟩ := by
  have ne : Q.post ≠ [] := by
    intro bad
    have small := (List.getElem?_eq_some_iff.mp at_).1
    rw [Q.steps_eq,bad,List.append_nil] at small
    omega
  have late := past F Q ht (prefixes F) later ev
  obtain ⟨x,w,hx,hw,shape,no⟩ := Q.cut ne
  have count := (plan H ht).count
  have next : ∃ xs, Q.todo = x :: xs := by
    rcases Q.last with h|⟨_,y,xs,_,_,hy,_⟩
    · exact (ne h.1).elim
    simp only [Q.script_eq,hy,List.getElem?_append_right le_rfl,Nat.sub_self,
      List.getElem?_cons_zero,Option.some.injEq] at hx
    subst y; exact ⟨_,hy⟩
  obtain ⟨xs,hxs⟩ := next
  rw [Q.script_eq,hxs,meetings,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at count
  unfold meetings at late
  have zero : x.meets = 0 := by omega
  obtain rfl := mismatch F ht (List.mem_of_getElem? hx) zero hw shape
    (H.visible_before ev later hw) no
  obtain ⟨v,rfl⟩ := shape
  exact ⟨_,hw⟩

theorem exact_before (F : Frame H) (ht : t.1.val = 0)
    (P : OpenPath H t z) (Q : Path H t z')
    (mark : Marks P i x) (pc : x.pc ≤ 89)
    (at_ : (H.runs t)[i]? = some r) {e : H.E} {y} (ev : H.X.ev e = .own t (t,i) k y) :
    i ≤ Q.pre.length := by
  by_contra! lt
  obtain ⟨v,hr⟩ := first_bad F ht Q at_ ev lt
  have vis := H.visible_before ev lt hr
  obtain ⟨d,hd⟩ := vis (k:=0) (j:=0) rfl
  obtain ⟨y,_,my,hy,shape⟩ := open_mark F ht P hd hr
  obtain rfl := (slot hy).loaded shape
  exact pc.not_gt ((my.pc mark (open_order ..)).mp lt)

theorem exact_leader (c : FA4SplitContext.Call) (p : Launched) (lead : tid t = 0) :
    write 22 scratch 0 ∈ trace t c p ∧ total scratch c.work ∈ trace t c p := by
  simp [trace,afterParams,throughIndex,zeros,fromQ,fromK,results,increments,lead]

theorem actual (ht : t.1.val = 0) (Q : Path H t z)
    (at_ : (H.runs t)[i]? = some r) (effect : r ≠ ⟨[],[]⟩) (le : i ≤ Q.pre.length) :
    ∃ x m, Marks Q i x ∧ Role H t m x ∧ x.shape m r := by
  rcases le.eq_or_lt with rfl|lt
  · have ne : Q.post ≠ [] := by
      intro eq
      simp only [Q.steps_eq,eq,List.append_nil,List.getElem?_eq_none (Nat.le_refl _)] at at_
      contradiction
    obtain ⟨x,w,hx,hw,shape,_⟩ := Q.cut ne
    cases Option.some.inj (hw.symm.trans at_)
    rw [show (S.prog.env t).start.meets = 0 from rfl,Nat.zero_add] at shape
    exact ⟨_,_,⟨_,hx,.inr ⟨rfl,rfl⟩⟩,cut_role Q ht hx,shape⟩
  have pre : Q.pre[i]? = some r := by
    rw [Q.steps_eq,List.getElem?_append_left lt] at at_
    exact at_
  obtain ⟨j,x,hx,rfl⟩ := Q.along.cover pre effect
  obtain ⟨w,hw,_,shape,_⟩ := action Q hx
  cases Option.some.inj (hw.symm.trans at_)
  have small := (List.getElem?_eq_some_iff.mp hx).1
  have hx' : (trace t c p)[j]? = some x := by
    rw [Q.script_eq,List.getElem?_append_left small]
    exact hx
  exact ⟨_,_,⟨j,hx',.inl ⟨small,rfl⟩⟩,done_role Q ht hx,shape⟩

end Lachesis.FA4SplitContext.Prepare
