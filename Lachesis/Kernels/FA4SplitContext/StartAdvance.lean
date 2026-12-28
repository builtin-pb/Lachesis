import Kernels.FA4SplitContext.StartPrefix
import Kernels.FA4SplitContext.SoftActive

/-! # Comparing two setup paths at a cut
Each script action in the shorter run is nonempty and strictly earlier
than the distinguished record. Its position therefore occurs among
the earlier positions of the longer run. -/
namespace Lachesis.FA4SplitContext.Tile.Start
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j k l m n w pc : Nat} {r : Record} {x : Entry Location} {z : State}
  {P : SetupPath H t z}


theorem prior_actions {as es : List (Entry Location)}
    {P : Combine.Path H t es z n}
    (A : Along 0 as ((H.runs t).take l)) (acts : ∀ y ∈ as, y.Active)
    (bound : l ≤ i) (pt : Combine.Point P i j) : as.length ≤ j := by
  have sub : (Finset.range as.length).image A.pos ⊆ (Finset.range j).image P.along.pos := by
    intro v hv
    obtain ⟨h,mem,rfl⟩ := Finset.mem_image.mp hv
    have hh := Finset.mem_range.mp mem
    obtain ⟨r,hr,sh,_⟩ := A.visit (List.getElem?_eq_getElem hh)
    have small := (List.getElem?_eq_some_iff.mp hr).1
    rw [List.length_take] at small
    have lt := (Nat.lt_min.mp small).1
    rw [List.getElem?_take_of_lt lt] at hr
    have li := lt.trans_le bound
    have pre : P.pre[A.pos h]? = some r := by
      have link := congrArg (fun rs : List Record => rs[A.pos h]?) P.steps_eq
      change (H.runs t)[A.pos h]? = (P.pre ++ P.post)[A.pos h]? at link
      rw [List.getElem?_append_left (li.trans_le pt.upper)] at link
      exact link.symm.trans hr
    obtain ⟨k,_,hk,eq⟩ := P.along.cover pre (acts _ (List.getElem_mem hh) sh)
    have point : Combine.Point P (A.pos h) k :=
      .inl ⟨(List.getElem?_eq_some_iff.mp hk).1,eq.symm⟩
    exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr ((point.order pt).mp li),eq⟩
  simpa only [Finset.card_image_of_injective _ A.strict.injective,
    Finset.card_image_of_injective _ P.along.strict.injective,Finset.card_range]
      using Finset.card_le_card sub

theorem onward {tail : List (Entry Location)} (F : Frame H) (ht : t.1.val=1)
    (P : Combine.Path H t (startup c f t (t.2.2.val/32) ++ x :: tail) z n)
    (A : Along 0 (startup c f t (t.2.2.val/32)) ((H.runs t).take l))
    (bound : l ≤ i) (hr : (H.runs t)[i]? = some r) (yes : r ≠ ⟨[],[]⟩)
    (posted : ∀ j < i, ∀ q, (H.runs t)[j]? = some q → H.Visible t j q) :
    ∃ h ≤ i, ∃ q, (H.runs t)[h]? = some q ∧ x.shape (setupCount (t.2.2.val/32)) q := by
  let es := startup c f t (t.2.2.val/32)
  have first : (es ++ x :: tail)[es.length]? = some x := by simp
  have count : meetings ((es ++ x :: tail).take es.length) = setupCount (t.2.2.val/32) := by
    rw [List.take_append_of_le_length le_rfl,List.take_length]
    simpa only [Nat.zero_add] using (setup_script H ht (t.2.2.val/32)).total
  have point : ∃ d ≤ i, ∃ j ≥ es.length, Combine.Point P d j ∧ ∃ q, (H.runs t)[d]? = some q := by
    rcases lt_or_ge P.pre.length i with lt|le
    · have post : P.post ≠ [] := by
        intro h
        rw [P.steps_eq,h,List.append_nil,List.getElem?_eq_none lt.le] at hr
        contradiction
      have hit := W15.past F P ht (K:=setupTable (t.2.2.val/32)) trivial
        ⟨x::tail,rfl⟩ (setup_script H ht _) (setupPaths H) post (posted _ lt)
      obtain ⟨_,q,_,hq,_⟩ := P.cut post
      exact ⟨_,lt.le,_,hit,.inr ⟨rfl,rfl⟩,q,hq⟩
    obtain ⟨j,y,pt,_⟩ := Combine.at_point P le hr yes
    exact ⟨_,le_rfl,j,prior_actions A (fun _ h => startup_active h) bound pt,pt,_,hr⟩
  obtain ⟨d,le,j,small,pt,q,hq⟩ := point
  rw [← count]
  rcases small.eq_or_lt with rfl|lt
  · exact ⟨_,le,_,hq,pt.shape first hq⟩
  obtain ⟨early,q',hq',shape,_⟩ := pt.prior lt first
  exact ⟨_,early.le.trans le,q',hq',shape⟩

end Lachesis.FA4SplitContext.Tile.Start
#print axioms Lachesis.FA4SplitContext.Tile.Start.onward
