import Kernels.TopkMask.LaneFinish

/-! # An exited peer passed every pending meeting of its block

The only tight case is the third reset barrier. There the waiting
thread already saw the flag. A peer which exited has seen it too,
so the two decisions to participate must agree.
-/

namespace Lachesis.TopkMask.History
open Front Exec Lane
variable {S : Launches} {H : History S} {t u : S.Thread}
  {i j k n : Nat} {e a : H.E} {l : Option Nat × Loc} {o : Offer} {y : Offers}

namespace Trace
variable (T : H.Trace t)

theorem exit_count (full : T.path.count = T.seq.full.length)
    (he : H.X.ev e = .own t (t,i) k .exit) :
    ∃ x, H.Checked t x ∧ count (H.runs t) i =
      T.limitMeet + 2 + (if Reset.clears x then 1 else 0) := by
  obtain ⟨n,x,get,_,w,j,lt,hj,eq⟩ := T.seq.finish.times
  have hr := T.reset_get hj
  have live : T.seq.endPos+j < T.path.count := full.symm ▸ (List.getElem?_eq_some_iff.mp hr).1
  have ho : ownAt H.runs t (T.path.pos (T.seq.endPos+j)) 0 0 = some .exit :=
    T.ownAt_of live hr rfl
  obtain ⟨b,hb⟩ := (H.exit_last he).1 ho
  obtain ⟨p,q,hp,own⟩ := H.own he
  have epos : i = p := congrArg Prod.snd hp
  subst p
  have eqpos : i = T.path.pos (T.seq.endPos+j) :=
    Nat.succ.inj ((H.exit_position own).1.symm.trans (H.exit_position ho).1)
  refine ⟨x,T.checked live hb get lt,?_⟩
  rw [eqpos,T.reset_time live hb,eq,w,Nat.add_assoc]

theorem meet_count (he : H.X.ev e = .own t (t,i) 0 (.meet l o y)) :
    let m := count (H.runs t) i
    m < T.limitMeet + 2 ∨ m = T.limitMeet + 2 ∧ ∃ x, H.Checked t x ∧ Reset.clears x := by
  obtain ⟨j,hj,pc,r,q,hit,rfl,ho⟩ := T.cover he
  have ex : exchanges r := ⟨_,_,_,_,_,ho⟩
  rcases T.meet_before_reset hj he hit ex with lt|⟨d,rfl⟩
  · exact .inl (by omega)
  obtain ⟨n,x,get,wp,w,_⟩ := T.seq.finish.times
  have rd : T.seq.done[d]? = some (pc,r) := by
    rw [Sequence.full,Sequence.actions,←List.append_assoc,Sequence.endPos,blockStart,
      ←List.length_append,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left] at hit
    exact hit
  have step := weight.next rd
  rw [ite_eq_left ex] at step
  have whole := weight.take_mono T.seq.done
    (show d+1 ≤ T.seq.done.length from (List.getElem?_eq_some_iff.mp rd).1)
  dsimp only at whole
  rw [List.take_length,w,step] at whole
  dsimp only
  rw [T.reset_time hj he]
  by_cases early : weight (T.seq.done.take d) < 2
  · exact .inl (by omega)
  have lt : n < d := by
    by_contra! le
    have bound := weight.take_mono T.seq.done (Nat.succ_le_succ le)
    dsimp only at bound
    rw [wp,step] at bound
    omega
  have set : Reset.clears x := by split at whole <;> first | assumption | omega
  rw [ite_eq_left set] at whole
  exact .inr ⟨by omega,x,T.checked hj he get lt,set⟩

end Trace

theorem UniformFlag.longer (flag : H.UniformFlag) (clean : ¬H.X.Failed)
    (hl : t.1 = u.1) (hc : t.2.1.val = u.2.1.val)
    (he : H.X.ev e = .own t (t,i) 0 (.meet l o y))
    (ha : H.X.ev a = .own u (u,j) k .exit) :
    count (H.runs t) i < count (H.runs u) j := by
  obtain ⟨U,full⟩ := H.terminal clean ha
  obtain ⟨T⟩ := H.trace t
  obtain ⟨x,⟨_,_,hx,rx⟩,eq⟩ := U.exit_count full ha
  rw [eq,←T.same_limit U hl (by rw [hc])]
  rcases T.meet_count he with less|⟨tight,y,⟨_,_,hy,ry⟩,clears⟩
  · omega
  have set := flag (x := y) (y := x) hl hc hy hx ry rx clears
  rw [ite_eq_left set]
  omega

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.UniformFlag.longer
