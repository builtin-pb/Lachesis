import Kernels.TopkMask.Weight
import Kernels.TopkMask.MeetingSites

/-! # The weight of a turn

A digit has 25 labels even if several of its segments are empty.
Every thread, including one with no add, executes five shuffles. -/

namespace Lachesis.TopkMask
open Front Lane Classical

variable {S : Launches} {t : S.Thread} {xs : Actions} {r i phase m k : Nat}

theorem Lane.free (a : ∀ f, Tagged t f xs) {pc : Nat} {z : Record} (h : (pc,z) ∈ xs) :
    Quiet z := by
  intro j l x ho hx
  obtain ⟨_,eq,_⟩ := a (fun _ => pc+1) h ho hx
  change pc = pc+1 at eq
  omega

namespace weight

theorem none (t : S.Thread) (h : ∀ f, Tagged t f xs) : weight xs = 0 :=
  silent (fun _ _ g => Lane.free h g)

@[simp] theorem signal (t : S.Thread) (p q n : Nat) (a x y : Val) :
    weight (Signal.actions t p q n a x y) = 0 :=
  none t (fun _ => Signal.tagged)

theorem handoff (h : Copy.Handoff t i phase m xs) : weight xs = 2 := by
  obtain ⟨a,x,y,b,c,rfl⟩ := h
  have he : weight (Copy.erased t i) = 0 := by
    unfold Copy.erased
    split
    · exact quiet Quiet.writes _
    · rfl
  simp only [append,signal,bar,he]

theorem setup (h : Setup.Start t k phase m xs) : weight xs = 4 := by
  obtain ⟨u,v,a,x,y,b,c,rfl⟩ := h
  have init : weight (Setup.initial t k) = 0 := by
    unfold Setup.initial
    split
    · exact quiet Quiet.writes _
    · rfl
  have aux : weight (Setup.aux t) = 0 := by
    unfold Setup.aux
    split
    · rw [cons,quiet Quiet.fence,quiet Quiet.writes]
    · rfl
  simp only [append,signal,bar,init,aux]

theorem segment (x : Radix.PassData) (t : S.Thread) (i phase d : Nat) {b : Nat} (hb : b < 25) :
    weight (x.segment t i phase d b) = 0 :=
  none t (fun _ => x.segment_tagged hb)

theorem digit {d : Nat} (h : Radix.Pass t i phase d m xs) : weight xs = 25 := by
  obtain ⟨x,rfl⟩ := h
  refine repeat_blocks (x.block t i phase d m) 1 ?_
  intro j hj
  rw [Radix.PassData.block,append,segment _ _ _ _ _ hj,bar]

theorem mask (h : Lane.Mask t r m xs) : weight xs = 7 := by
  obtain ⟨y,k,u,q,steps,extra,w,o,len,rep,he,rfl⟩ := h
  have extra_w : weight extra = 0 := by
    rcases he with rfl|⟨_,_,_,_,_,rfl⟩
    · rfl
    · exact quiet Quiet.add _
  have steps_w : weight steps = 5 := by
    rw [weight, List.filter_eq_self.mpr, len]
    intro p hp
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hp
    have hlt := (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨a,v,l,z,ha,step⟩ := rep j (by omega)
    obtain rfl := Option.some.inj (hj.symm.trans ha)
    apply decide_eq_true
    cases step <;> exact ⟨_,_,_,0,0,rfl⟩
  simp only [append,bar,extra_w,steps_w]
  rw [none t (fun _ => opening_tagged y),none t (fun _ => loads_tagged q),
    none t (fun _ => masked_tagged _ o)]

theorem selected {a : Turn} (h : a.Selected t i r) : weight a.actions = 111 := by
  obtain ⟨o,first,passes,last,start,hp,hm,eq⟩ := h
  rw [eq, append,append,append,none t (fun _ => stage_quiet),setup start,
    repeat_blocks passes 25 (fun d hd => digit (hp d hd)),mask hm]

theorem copied {a : Turn} (h : a.Copied t i r) : weight a.actions = 2 := by
  obtain ⟨o,last,exit,eq⟩ := h
  rw [eq,append,none t (fun _ => copy_quiet),handoff exit]

theorem turn {a : Turn} (h : a.Correct t i r) :
    weight a.actions = if a.ordinary t then 111 else 2 := by
  unfold Turn.Correct at h
  split at h
  · rw [ite_eq_left (by assumption),selected h]
  · rw [ite_eq_right (by assumption),copied h]

end weight
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.weight.turn
