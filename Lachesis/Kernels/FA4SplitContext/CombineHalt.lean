import Kernels.FA4SplitContext.CombineBlocked

/-! # A nonempty cut cannot stall in combine

Choose a block with a blocked access. Its meeting count is constant
across all its lanes. A least missing arrival would have to belong to
a lane already waiting at a rank at least as large, a contradiction. -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {t : S.Thread} {p f a : Launched}
  {σ : Stall c S p f a} {k m n : Nat} {b : σ.E} {xs : List (Entry Location)}

theorem Phase.unique (a : Phase n m k) {j} (b : Phase n m j) : k = j := by
  unfold Phase at a b
  omega

theorem halt (G : Supply σ.H) (U : σ.H.Units) (round : σ.Round 2)
    (q : Route σ.H t n xs) (wait : σ.Waiting t b) :
    ∃ N, Reached σ.H t (meetings xs) N ∧
      ¬∀ u : S.Thread, u.1.val = 2 → u.2.1.val = t.2.1.val → Reached σ.H u (meetings xs) N := by
  obtain ⟨_,⟨P⟩⟩ := q.path
  obtain ⟨i,j,x,r,k,o,pt,hx,hr,ev,one,⟨v,arrival⟩,stage⟩ := waiting_site G U q P wait
  let m := meetings (xs.take j)
  have hm := meet_lt hx one
  have early : ∀ h < i, ∀ k, σ.H.Posted t h k :=
    fun _ lt _ => σ.before wait.1 ev (.inl lt)
  have posted : σ.H.Posted t i 0 := σ.before wait.1 ev (.inr ⟨rfl,by
    rcases stage with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide⟩)
  have sent : AtWarp σ.H t m := by
    obtain ⟨w,hw⟩ := posted (j:=1) (x:=.acc ⟨[(S.prog.env t).meet full m],
      .rmw .weak .rendezvousArrive none v⟩) (by rw [ownAt,hr]; exact arrival)
    exact ⟨w,_,_,_,_,hw⟩
  have blocked := round.blocked t q.third b wait
  rcases stage with ⟨rfl,v,rfl⟩|⟨rfl,pc,u,rfl⟩
  · refine ⟨2*m,before_wait q σ.frame G U pt hx early sent (by omega) (by intro; omega),?_⟩
    intro all
    apply σ.meet_answer (instances σ.H) q.third blocked ev
    intro u same ux _
    exact (all u ((congrArg Fin.val same).trans q.third) ux m hm).1 le_rfl
  have phase := q.phase σ.frame G U pt hx one hr (by exact Nat.le_refl 4)
  have arrived : Arrived σ.H t m (σ.H.barIndex t i) :=
    ⟨i,pc,u,hr,σ.before wait.1 ev (.inr ⟨rfl,by decide⟩),rfl⟩
  refine ⟨2*m+1,before_wait q σ.frame G U pt hx early sent le_rfl ?_,?_⟩
  · intro _ k tag
    rwa [tag.unique phase]
  intro all
  apply σ.bar_answer (barriers σ.H) q.third blocked wait.1 hr ev
  intro w same ux
  obtain ⟨j,pc',v,rec,post,num⟩ :=
    (all w ((congrArg Fin.val same).trans q.third) ux m hm).2 le_rfl _ phase
  exact ⟨j,m,pc',v,rec,post,num⟩

theorem no_stall (G : Supply σ.H) (U : σ.H.Units) (round : σ.Round 2) : False := by
  classical
  obtain ⟨t,ht,b,wait⟩ := round.pending
  obtain ⟨n,xs,q⟩ := route σ.H ht
  have missing := halt G U round q wait
  obtain ⟨M,_,bad⟩ := missing
  generalize hx : t.2.1.val = x at bad
  have gap : ∃ N, ¬∀ u : S.Thread, u.1.val = 2 → u.2.1.val = x →
      Reached σ.H u (meetings xs) N := ⟨M,bad⟩
  apply Nat.find_spec gap
  intro u hu ux
  obtain ⟨ys,r,count⟩ := q.neighbor σ.frame G U hu (ux.trans hx.symm)
  rcases round.peers u hu with ex|⟨d,blocked⟩
  · have end' := after_exit (M:=Nat.find gap) r σ.frame G U ex
    rw [count] at end'
    exact end'
  obtain ⟨N,reach,no⟩ := halt G U round r blocked
  rw [count] at reach no
  rw [ux] at no
  exact reach.lower (Nat.find_min' gap no)

end Lachesis.FA4SplitContext.Combine

#print axioms Lachesis.FA4SplitContext.Combine.no_stall
