import Kernels.FA4Backward.Closed

/-! # Numbering actions in a stalled or complete execution

A disputed action still has an ordinal. Only its reply is in question.
The embedding agrees with the log of a finished thread, so the same
ordinals serve for ordering, progress and the calculation. -/

namespace Lachesis.Backward
open Front Setup Script

namespace Script

variable {S : Launches} {H : History S} {t : S.Thread} {A : Type} {p : Script A}
  {f g : List A} {rs log : List Record} {pos : Nat → Nat}

structure Embedding (p : Script A) (H : History S) (t : S.Thread)
    (f : List A) (pos : Nat → Nat) : Prop where
  mono : StrictMono pos
  observed : ∀ ⦃i r⦄, (H.runs t)[i]? = some r → H.Present t i →
    Quiet t r ∨ ∃ j a m, f[j]? = some a ∧ pos j = i ∧ p.shape a m r
  prior : ∀ ⦃i j a⦄, H.Present t i → pos j < i → f[j]? = some a →
    ∃ r m, (H.runs t)[pos j]? = some r ∧ p.shape a m r ∧ p.reply a m r
  finish : p.Finished t (H.runs t) f →
    ∃ bs, p.finish bs ∧ p.Positions t 0 (H.runs t) f bs.reverse pos

theorem Positions.lookup_action (h : p.Positions t 0 rs f log pos)
    {j a} (ha : f[j]? = some a) :
    ∃ r m, rs[pos j]? = some r ∧ p.shape a m r ∧ p.reply a m r := by
  obtain ⟨_,_,hr,hs,hy⟩ := h.seen _ _ ha
  exact ⟨_,_,hr,hs,hy⟩

theorem Positions.action_of (h : p.Positions t 0 rs f log pos)
    {i r} (hr : rs[i]? = some r) :
    Quiet t r ∨ ∃ j a m, f[j]? = some a ∧ pos j = i ∧ p.shape a m r := by
  rcases h.cover i r hr with q|⟨j,hj,rfl⟩
  · exact .inl q.1
  have ha := List.getElem?_eq_getElem hj
  obtain ⟨_,_,he,shape,_⟩ := h.lookup_action ha
  obtain rfl := Option.some.inj (he.symm.trans hr)
  exact .inr ⟨_,_,_,ha,rfl,shape⟩

theorem Finished.embedding (h : p.Finished t (H.runs t) f) :
    ∃ pos, p.Embedding H t f pos := by
  obtain ⟨bs,pos,ok,path⟩ := h
  exact ⟨pos,path.mono,fun _ _ hr _ => path.action_of hr,
    fun _ _ _ _ _ ha => path.lookup_action ha, fun _ => ⟨bs,ok,path⟩⟩

private def extend (pos : Nat → Nat) (k n j : Nat) :=
  if j < k then pos j else n + (j-k)

private theorem ext_mono (path : p.Positions t 0 rs f log pos) :
    StrictMono (extend pos f.length rs.length) := by
  intro x y lt
  unfold extend
  split
  · next h =>
    split
    · exact path.mono lt
    obtain ⟨_,_,hr,_⟩ := path.lookup_action (List.getElem?_eq_getElem h)
    exact lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hr).1 (Nat.le_add_right ..)
  split <;> omega

end Script

namespace Slots

variable {S : Launches} {H : History S} {t : S.Thread} {A : Type} {f : List A}
    {program : S.Thread → Script A} {form : S.Thread → Nat → Record → Prop} {κ n : Nat}

theorem Uniform.embedding (D : Setup S) (u : Uniform program form H κ)
    (ht : t.1.val = κ)
    (sim : Flow.Sim (S.prog.env t) (fun _ _ => True) ((program t).plan t) n
      (S.prog.env t).start (f,[])) :
    ∃ pos, (program t).Embedding H t f pos := by
  by_cases fin : (program t).Finished t (H.runs t) f
  · exact fin.embedding
  obtain ⟨_,run⟩ := H.issued.1 t
  obtain ⟨pre,post,k,g,cs,eq,_,reads,last⟩ := follow sim run
  obtain ⟨acts,log,pos,rfl,_,_,path⟩ := reads.positions
  change (program t).Positions t 0 pre acts log pos at path
  have atEnd : (H.runs t)[pre.length]? = post[0]? := by
    rw [eq,List.getElem?_append_right le_rfl,Nat.sub_self]
  have bound {i} (pe : H.Present t i) : i ≤ pre.length := by
    by_contra! gt
    have hc := pe.before gt
    cases last with
    | more | exited =>
      obtain ⟨a,b,y,he⟩ := pe
      obtain ⟨_,j,e,h⟩ := H.own he
      obtain rfl := (Prod.mk.inj e).2
      rw [ownAt,eq,List.append_nil,List.getElem?_eq_none (by omega)] at h
      cases h
    | field _ hn => exact hn (Fields.heard H D atEnd (fun h => hc h))
    | wrong hs hn => exact hn (u.reply D ht atEnd hc hs)

  refine ⟨_,ext_mono path,?_,?_,fun hf => (fin hf).elim⟩
  · intro i r hr pe
    rcases (bound pe).lt_or_eq with lt|rfl
    · rw [eq,List.getElem?_append_left lt] at hr
      rcases path.action_of hr with q|⟨j,a,m,ha,e,shape⟩
      · exact .inl q
      have hj := (List.getElem?_eq_some_iff.mp ha).1
      exact .inr ⟨j,a,m,(List.getElem?_append_left hj).trans ha,
        by rw [extend,ite_eq_left hj,e],shape⟩
    rw [atEnd] at hr
    cases last with
    | more | exited => cases hr
    | field h _ => cases hr; exact .inl (.inr h)
    | wrong h _ =>
      cases hr
      exact .inr ⟨acts.length,_,_,by rw [List.getElem?_append_right le_rfl,Nat.sub_self]; rfl,
        by simp [extend],h⟩
  intro i j a pe lt ha
  have l := lt_of_lt_of_le lt (bound pe)
  have hj : j < acts.length := by
    unfold extend at l
    split at l <;> omega
  rw [List.getElem?_append_left hj] at ha
  rw [extend,ite_eq_left hj] at l ⊢
  rw [eq,List.getElem?_append_left l]
  exact path.lookup_action ha

end Slots
end Lachesis.Backward
#print axioms Lachesis.Backward.Slots.Uniform.embedding
