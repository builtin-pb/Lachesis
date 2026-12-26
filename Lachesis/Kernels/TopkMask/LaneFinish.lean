import Kernels.TopkMask.LaneLimit

/-! # The two or three meetings of the reset

Split the tail at the flag read and the exit. A meeting after the
second one witnesses the read and the decision to clear. An exit
witnesses the read and all the meetings selected by that decision.
-/

namespace Lachesis.TopkMask
open Front Exec Lane
variable {S : Launches} {H : History S} {t : S.Thread} {phase m : Nat}
  {i j k n pc : Nat} {r : Record} {e : H.E} {x : Ev (Option Nat × Loc)}

theorem Reset.Finish.times {xs : Actions} (h : Reset.Finish t phase m xs) :
    ∃ (n : Nat) (x : Told × Pick),
      xs[n]? = some (770,Action.reads [Reset.flag t] x.1) ∧
      weight (xs.take (n+1)) = 2 ∧ weight xs = 2 + (if Reset.clears x then 1 else 0) ∧
      ∃ j > n, xs[j]? = some (788,⟨[[.exit]],[]⟩) ∧ weight (xs.take j) = weight xs := by
  obtain ⟨a,q,b,y,c,rfl⟩ := h
  let pre := Bar.item t Site.last m a ++ Reset.wrote t phase q ++ Bar.item t Site.flag (m+1) b
  let test := [(770,Action.reads [Reset.flag t] y.1)]
  let tail := if Reset.clears y then
    Reset.bins t ++ Bar.item t Site.cleared (m+2) c ++ Reset.released t else []
  have wp : weight pre = 2 := by
    have ww : weight (Reset.wrote t phase q) = 0 := by
      unfold Reset.wrote
      split
      · exact weight.none t (fun _ =>
          Quiet.fence.cons (Quiet.add.cons (Quiet.writes.cons Quiet.fence.tagged)))
      · rfl
    unfold pre
    rw [weight.append,weight.append,ww,weight.bar,weight.bar]
  have wt : weight test = 0 := weight.quiet Quiet.reads _
  have ws : weight tail = if Reset.clears y then 1 else 0 := by
    unfold tail
    split
    · have zb : weight (Reset.bins t) = 0 := by
        unfold Reset.bins
        split
        · apply weight.silent
          intro p z h
          obtain ⟨j,_,eq⟩ := List.mem_map.mp h
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact Quiet.writes
        · rfl
      have zr : weight (Reset.released t) = 0 := by
        unfold Reset.released
        split
        · exact weight.none t (fun _ => Quiet.fence.cons Quiet.writes.tagged)
        · rfl
      rw [weight.append,weight.append,zb,weight.bar,zr]
    · rfl
  have we : weight [(788,(⟨[[.exit]],[]⟩ : Record))] = 0 := by
    apply weight.quiet
    intro k j x h
    have hx := Lane.mem_flat h
    simp at hx
    subst x
    simp [Special]
  let all := pre ++ test ++ tail
  have wa : weight all = 2 + (if Reset.clears y then 1 else 0) := by
    simp only [all,weight.append,wp,wt,ws,Nat.add_zero]
  have eq : pre ++ Reset.ending t m y c = all ++ [(788,⟨[[.exit]],[]⟩)] := by
    simp only [all,Reset.ending,test,tail,List.append_assoc]
  refine ⟨pre.length,y,?_,?_,?_,all.length,?_,?_,?_⟩
  · change (pre ++ Reset.ending t m y c)[pre.length]? = _
    rw [List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  · change weight ((pre ++ Reset.ending t m y c).take _) = _
    rw [weight.before,wp]
    have take : (Reset.ending t m y c).take 1 = test := by
      simp [Reset.ending,test]
    rw [take,wt]
  · change weight (pre ++ Reset.ending t m y c) = _
    rw [eq,weight.append,we,Nat.add_zero,wa]
  · simp [all,test]
  · change (pre ++ Reset.ending t m y c)[all.length]? = _
    rw [eq,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  · change weight ((pre ++ Reset.ending t m y c).take _) = weight (pre ++ Reset.ending t m y c)
    rw [eq,List.take_left,weight.append all,we,Nat.add_zero]

namespace History

def Checked (H : History S) (t : S.Thread) (x : Told × Pick) : Prop :=
  ∃ i : Nat, ∃ e, H.X.ev e = .own t (t,i) 0 (.acc ⟨Reset.flag t,.read .weak .ret (x.1.own 0)⟩) ∧
    (H.runs t)[i]? = some (Action.reads [Reset.flag t] x.1)

namespace Trace
variable (T : H.Trace t)

theorem reset_get (hit : T.seq.done[j]? = some (pc,r)) :
    T.seq.full[T.seq.endPos+j]? = some (pc,r) := by
  rw [Sequence.full,Sequence.actions,←List.append_assoc,Sequence.endPos,blockStart,
    ←List.length_append,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,hit]

theorem checked {a : Told × Pick} (hj : T.seq.endPos+j < T.path.count)
    (he : H.X.ev e = .own t (t,T.path.pos (T.seq.endPos+j)) k x)
    (hit : T.seq.done[n]? = some (770,Action.reads [Reset.flag t] a.1)) (lt : n < j) :
    H.Checked t a := by
  have hr := T.reset_get hit
  have po := Nat.add_lt_add_left lt T.seq.endPos
  obtain ⟨v,hv,_⟩ := T.prior (k' := 0) (l := 0) hj he (.inl po) hr
    (x' := .acc ⟨Reset.flag t,.read .weak .ret (a.1.own 0)⟩) rfl
  exact ⟨_,v,hv,T.get (po.trans hj) hr⟩

end Trace
end History
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Reset.Finish.times
