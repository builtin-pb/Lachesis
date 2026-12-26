import Kernels.TopkMask.SignalSite
import Kernels.TopkMask.RangeHandoff

/-! # The leader signals on both row paths

The copy and setup each signal once. On a selected row segment
three of each pass adds one more instance. The offset in the full
script is also the position used by the access classifiers. -/

namespace Lachesis.TopkMask
open Front
set_option Elab.async false
variable {S : Launches} {H : History S} {t : S.Thread} {T : H.Trace t}
  {i d j b : Nat} {z : Record} {pc : Nat}

theorem Copy.Row.signal (r : Copy.Row T i) (lead : t.2.2.val = 0) :
    ∃ a : Signal.Site t T.seq.full (T.seq.atRow i).phase (T.seq.atRow i).meets,
      a.index = r.index 0 := by
  obtain ⟨v,x,y,b,c,eq⟩ := r.handoff
  refine ⟨Signal.Site.from_block t lead 174 181 Site.copyWait _ _ (r.index 0) v x y b ?_ ?_,rfl⟩
  · intro j hj
    rw [show r.index 0 + j = r.index j by unfold index; omega]
    let xs := Signal.actions t 174 181 (3*((T.seq.atRow i).phase+1)) v x y ++
      Bar.item t Site.copyWait (T.seq.atRow i).meets b
    have lt : j < xs.length := by rw [show xs.length = 4 by unfold xs; rw [Signal.actions,ite_eq_left lead]; rfl]; exact hj
    obtain ⟨p,q,h⟩ : ∃ p q, xs[j]? = some (p,q) := by rw [List.getElem?_eq_getElem lt]; exact ⟨_,_,rfl⟩
    change _ = xs[j]?
    rw [h]
    apply r.last_get
    rw [eq,List.append_assoc,List.getElem?_append_left lt]
    exact h
  · have bound : r.first.length + 0 ≤ (T.seq.atRow i).actions.length := by
      rw [r.eq,List.length_append]; exact Nat.add_le_add_left (Nat.zero_le _) _
    rw [index,T.work_weight r.live bound]
    change _ + weight (((T.seq.atRow i).actions).take _) = _
    have act : (T.seq.atRow i).actions = r.first ++ r.last := r.eq
    have zero : weight r.first = 0 := weight.none t (fun _ => copy_quiet)
    rw [act,Nat.add_zero,List.take_left,zero,Nat.add_zero]

namespace Radix.Row
variable (r : Row T i)

theorem setup_signal (lead : t.2.2.val = 0) :
    ∃ a : Signal.Site t T.seq.full (T.seq.atRow i).phase ((T.seq.atRow i).meets+2),
      a.index = r.setupIndex 3 := by
  obtain ⟨u,v,a,x,y,b,c,eq⟩ := r.setup
  refine ⟨Signal.Site.from_block t lead 352 358 Site.startWait _ _ (r.setupIndex 3) a x y b ?_ ?_,rfl⟩
  · intro j hj
    rw [show r.setupIndex 3 + j = r.setupIndex (3+j) by unfold setupIndex; omega]
    let xs := Signal.actions t 352 358 (3*((T.seq.atRow i).phase+1)) a x y ++
      Bar.item t Site.startWait ((T.seq.atRow i).meets+2) b
    have lt : j < xs.length := by rw [show xs.length = 4 by unfold xs; rw [Signal.actions,ite_eq_left lead]; rfl]; exact hj
    obtain ⟨p,q,h⟩ : ∃ p q, xs[j]? = some (p,q) := by rw [List.getElem?_eq_getElem lt]; exact ⟨_,_,rfl⟩
    change _ = xs[j]?
    rw [h]
    apply r.setup_get
    rw [eq,Setup.initial,ite_eq_left lead,Signal.actions,ite_eq_left lead]
    unfold xs at h
    rw [Signal.actions,ite_eq_left lead] at h
    interval_cases j <;> exact h
  · have len : 3 ≤ r.first.length := by
      rw [eq,Setup.initial,ite_eq_left lead]
      simp only [List.length_append,Bar.item,List.length_singleton]
      omega
    have le : r.stage.length + 3 ≤ (T.seq.atRow i).actions.length := by
      rw [r.eq,List.length_append,List.length_append,List.length_append]; omega
    rw [setupIndex,T.work_weight r.live le,r.setup_weight _ len]
    have three : r.first.take 3 = Bar.item t Site.keys (T.seq.atRow i).meets u ++
        Setup.initial t (T.seq.atRow i).value ++ Bar.item t Site.seed ((T.seq.atRow i).meets+1) v := by
      rw [eq,Setup.initial,ite_eq_left lead]; rfl
    rw [three,weight.append,weight.append,weight.bar,weight.bar,Setup.initial,ite_eq_left lead,
      weight.quiet Lane.Quiet.writes]

theorem block_get (hd : d < 4) (hb : b < 25)
    (hit : ((r.data d).block t i (T.seq.atRow i).phase d
      ((T.seq.atRow i).meets+4+25*d) b)[j]? = some (pc,z)) :
    T.seq.full[r.index d b j]? = some (pc,z) := by
  let g := (r.data d).block t i (T.seq.atRow i).phase d ((T.seq.atRow i).meets+4+25*d)
  have pass : (r.passes d)[blockStart g b + j]? = some (pc,z) :=
    (TopkMask.block_get g hb (List.getElem?_eq_some_iff.mp hit).1).trans hit
  have all := (TopkMask.block_get r.passes hd (List.getElem?_eq_some_iff.mp pass).1).trans pass
  have h : (T.seq.atRow i).actions[r.offset d b j]? = some (pc,z) := by
    have pos : r.offset d b j = (r.stage ++ r.first).length +
        (blockStart r.passes d + (blockStart g b + j)) := by
      simp only [offset,List.length_append,g,Nat.add_assoc]
    rw [r.eq,pos,List.append_assoc,List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,List.getElem?_append_left (List.getElem?_eq_some_iff.mp all).1]
    exact all
  exact (T.seq.work_get r.live (List.getElem?_eq_some_iff.mp h).1).trans h

theorem digit_signal (lead : t.2.2.val = 0) (hd : d < 4) :
    ∃ a : Signal.Site t T.seq.full ((T.seq.atRow i).phase+d+1) ((T.seq.atRow i).meets+4+25*d+3),
      a.index = r.index d 3 0 := by
  let x := (r.data d).exchange
  let xs := (r.data d).block t i (T.seq.atRow i).phase d ((T.seq.atRow i).meets+4+25*d) 3
  have len : xs.length = 4 := by
    unfold xs
    rw [PassData.block,PassData.segment,Signal.actions,ite_eq_left lead]
    rfl
  refine ⟨Signal.Site.from_block t lead 456 462 Site.binWait _ _ (r.index d 3 0)
    x.mark x.tested x.poll x.after ?_ ?_,rfl⟩
  · intro j hj
    rw [show r.index d 3 0 + j = r.index d 3 j by unfold index offset; omega]
    change _ = xs[j]?
    obtain ⟨p,q,h⟩ : ∃ p q, xs[j]? = some (p,q) := by
      rw [List.getElem?_eq_getElem (by omega)]
      exact ⟨_,_,rfl⟩
    rw [h]; exact r.block_get hd (by decide) h
  · have lt : 0 < (r.segment d 3).length := by
      rw [segment,PassData.segment,Signal.actions,ite_eq_left lead]; exact Nat.zero_lt_succ _
    obtain ⟨p,q,h⟩ : ∃ p q, (r.segment d 3)[0]? = some (p,q) := by
      rw [List.getElem?_eq_getElem lt]
      exact ⟨_,_,rfl⟩
    have bound := (List.getElem?_eq_some_iff.mp (r.work hd (by decide) h)).1
    rw [index,T.work_weight r.live bound.le,r.segment_weight hd (by decide) (Nat.zero_le _)]
    omega

end Radix.Row
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Radix.Row.digit_signal
