import Kernels.SparseAttention.HangEarly

/-! # No pending named barrier can be first -/

namespace Lachesis.SparseAttention.Progress
open Front Exec Stall

variable {k : KLaunch} {d : KDecoded} {S : Stall k d} {t u : Thread k}
  {x : Point} {b : S.E} {i j m n p q : Nat} {c : Bar}
  {a : Access Loc Empty .thread}

theorem Least.peer (z : Least S t x) (mem : x ∈ itinerary S.H u)
    (pend : Pending S u x) : Least S u x := ⟨mem,pend,z.minimal⟩

private theorem Least.passage (z : Least S t (bar n c)) (w : Waiting S t i p a b)
    (v : Witness S.H t i (bar n c)) :
    ∃ e r s, S.H.X.ev e = .own t (t,i) 2 (Named.arrival t.1 c r) ∧
      S.G.ev b = .own t (t,i) 3 (Named.passage t.1 c r s) := by
  obtain ⟨r,hr,pc,u,rfl⟩ := v.effect
  obtain ⟨j,hit,block⟩ := blocks_at w hr
  rcases p with _|_|_|_|p <;> rcases j with _|_|j <;>
    simp [Named.record,Tree.met] at hit
  · subst a; cases block
  · subst a
    exact (z.no_reached rfl w rfl (.inl rfl)).elim
  · unfold Named.arrival at hit
    cases hit; cases block
  · have ev := w.event
    rw [← hit] at ev
    change (S.runs t)[i]? = some _ at hr
    obtain ⟨e,he⟩ := w.before (.inr ⟨rfl,show 2 < 3 by decide⟩)
      (z := Named.arrival t.1 c (u.own 2)) (n := 0) (by rw [own_at hr]; rfl)
    exact ⟨e,_,_,he,ev⟩

theorem Least.posted (z : Least S t (bar n c)) (mem : bar n c ∈ itinerary S.H u)
    (hc : u.1 = t.1) : Named.Posted S.H u c (cycle S.H u n c) := by
  rcases z.status hc mem le_rfl with ⟨j,here,v⟩|⟨_,j,q,y,b,w,v⟩
  · obtain ⟨r,hr,pc,a,rfl⟩ := v.effect
    obtain ⟨e,he⟩ := here j le_rfl (p := 2) (q := 0)
      (z := Named.arrival u.1 c (a.own 2)) (by rw [own_at hr]; rfl)
    exact ⟨j,e,_,v.turn c,he⟩
  · obtain ⟨e,r,_,he,_⟩ := (z.peer mem ⟨_,_,_,_,w,v⟩).passage w v
    exact ⟨j,e,r,v.turn c,he⟩

theorem Least.no_named (z : Least S t (bar n c)) : False := by
  obtain ⟨i,_,_,_,w,v⟩ := z.stuck
  obtain ⟨e,_,_,he,wait⟩ := z.passage w v
  have member : Named.Member t c := by
    obtain ⟨u,_,_,_,at_,_,_,ev⟩ :=
      Named.arrives (H := S.H) (c := t.1) (b := c) he (by simp [In,fp,he,Named.arrival,Ev.fp])
    obtain rfl := (Event.own.inj (ev.symm.trans he)).1
    exact at_.member

  refine AnswersLast.not_blocked ?_ (S.blocked _ w.waits)
  refine Named.answer S.setup S.issued S.ex S.hang S.clean S.sub S.ok he wait ?_
  intro u hc hu
  obtain ⟨mem,eq⟩ := barPartner z.mem member hc hu
  have posted := z.posted mem hc
  rw [eq] at posted
  rw [show Named.turn (S.runs t) t.1 c i = cycle S.H t n c from v.turn c]
  exact posted

end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.Least.no_named
