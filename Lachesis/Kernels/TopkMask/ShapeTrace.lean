import Kernels.TopkMask.Plain
import Kernels.TopkMask.Thread
import Kernels.TopkMask.RangeOutput
import Kernels.TopkMask.RangeStageEvents
import Kernels.TopkMask.RadixTagged
import Kernels.TopkMask.RadixPositions

/-! # Shape of every memory access, including a stopped instruction -/

namespace Lachesis.TopkMask
open Front
variable {S : Launches} {t : S.Thread} {xs : Actions} {m i r phase d : Nat}

theorem Radix.Pass.shape (h : Radix.Pass t i phase d m xs) : Shaped t xs := by
  obtain ⟨a,rfl⟩ := h
  intro pc z hit
  obtain ⟨_,hu⟩ := List.mem_iff_getElem?.mp hit
  obtain ⟨b,hb,_,_,⟨_,seg⟩|⟨_,bar⟩⟩ := a.position hu
  · intro k j y hy
    left
    have h := a.access (List.mem_of_getElem? seg) hy hb
    cases h <;> refine ⟨?_,?_,?_⟩
    all_goals first
      | exact Window.state
      | exact Window.shared _
      | exact Scalar.load _
      | exact Scalar.store _ _
      | exact Scalar.add _ _ _
      | exact Scalar.wait _ _
      | exact Scalar.test _ _
      | exact True.intro
      | rfl
  · exact Shape.meet (Lane.Meeting.of_item (Radix.bar_line hb) bar)

theorem VectorPass.Outputs.shape {f ld st : Nat → Nat} {a : Replies}
    (h : VectorPass.Outputs t r f ld st a xs) : Shaped t xs := by
  intro pc z hit k j a ha
  obtain ⟨_,hu⟩ := List.mem_iff_getElem?.mp hit
  obtain ⟨_,_,_,_,⟨_,_,eq⟩|⟨_,_,eq⟩⟩ := h.classify hu ha
  · cases eq
    exact .inl ⟨.heap 2 _,.load _,trivial⟩
  · cases eq
    exact .inl ⟨.heap 3 _,.store _ _,trivial⟩

theorem Stage.shape (t : S.Thread) (r m : Nat) (o : Replies) :
    Shaped t (Stage.script t r Script.finish m o) := by
  intro pc z hit k j a ha
  obtain ⟨_,hu⟩ := List.mem_iff_getElem?.mp hit
  obtain ⟨_,_,_,⟨_,_,_,eq⟩|⟨_,_,_,_,_,eq⟩⟩ := Stage.classify hu ha
  · cases eq
    exact .inl ⟨.heap 2 _,.load _,trivial⟩
  · cases eq
    exact .inl ⟨.shared _,.store _ _,trivial⟩

theorem Lane.Mask.shape (h : Lane.Mask t r m xs) : Shaped t xs := by
  obtain ⟨y,p,u,q,steps,extra,w,o,hlen,sites,ex,rfl⟩ := h
  have start : Shaped t (Lane.opening t y) := by
    unfold Lane.opening
    apply Shape.cons (Shape.load (.shared _))
    split
    · exact (Shape.write (.shared _)).one
    · exact Shaped.nil
  have loads : Shaped t (Lane.loads t q) := by
    intro pc z hit
    obtain ⟨j,_,eq⟩ := List.mem_map.mp hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact Shape.load (.shared _)
  have sh : Shaped t steps := by
    intro pc z hit
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hit
    have hj' : j < 5 := by have := (List.getElem?_eq_some_iff.mp hj).1; omega
    obtain ⟨a,v,l,h,eq,rep⟩ := sites j hj'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hj.symm.trans eq))
    exact Shape.meet (Lane.Meeting.of_reply hj' rep)
  have hx : Shaped t extra := by
    rcases ex with rfl|⟨_,_,_,_,_,rfl⟩
    · exact Shaped.nil
    · exact (Shape.add (.shared _)).one
  exact (((((start.append (Shaped.bar (pc := Site.pivot) rfl)).append loads).append sh).append hx).append
    (Shaped.bar (pc := Site.totals) rfl)).append (Lane.outputs t r _ (m+7) o).shape

theorem Turn.Correct.shape {a : Turn} (h : a.Correct t i r) : Shaped t a.actions := by
  unfold Turn.Correct at h
  split at h
  · obtain ⟨o,first,passes,last,hf,hp,hm,eq⟩ := h
    rw [eq]
    have hs : Shaped t ((List.range 4).flatMap passes) := by
      intro pc z hit
      obtain ⟨j,hj,mem⟩ := List.mem_flatMap.mp hit
      exact (hp _ (List.mem_range.mp hj)).shape mem
    exact (((Stage.shape t r a.meets o).append hf.shape).append hs).append hm.shape
  · obtain ⟨o,last,hf,eq⟩ := h
    rw [eq]
    exact (Copy.outputs t r a.meets o).shape.append hf.shape

theorem Sequence.shape (s : Sequence t 0) : Shaped t s.full := by
  apply Shaped.append
  · intro pc z hit
    rcases Entry.first_mem t hit with ⟨_,_,rfl⟩|⟨j,p,hp,rfl⟩
    · intro k j a ha
      have := Lane.mem_flat ha
      simp at this
    · exact Shape.load (.param hp)
  · apply Shaped.append
    · intro pc z hit
      obtain ⟨i,hi,hit⟩ := List.mem_flatMap.mp hit
      rcases List.mem_append.mp hit with par|hit
      · obtain ⟨p,hp,_,rfl⟩ := Entry.argument_mem t par
        exact Shape.load (.param hp)
      · rcases List.mem_cons.mp hit with eq|hit
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact Shape.load (.heap 1 _)
        · exact (s.rows_ok i (List.mem_range.mp hi)).shape hit
    · exact s.finish.shape

theorem History.shape (H : History S) {e : H.E} {n k : Nat} {x}
    (he : H.X.ev e = .own t (t,n) k x) :
    ∃ z : Record, (H.runs t)[n]? = some z ∧ Shape t z ∧
      ∃ j : Nat, (z.own[k]?).bind (·[j]?) = some x := by
  obtain ⟨T⟩ := H.trace t
  obtain ⟨j,hj,pc,z,l,hz,rfl,own⟩ := T.cover he
  exact ⟨_,T.get hj hz,T.seq.shape (List.mem_of_getElem? hz),_,own⟩

end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.History.shape
