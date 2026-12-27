import Kernels.SparseAttention.HangRoom

/-! # Only the leader posts the extra allocator arrival -/

namespace Lachesis.SparseAttention.Progress
open Front Exec Stall

variable {k : KLaunch} {d : KDecoded} {S : Stall k d} {t : Thread k}
  {b : S.E} {i n p : Nat} {a : Access Loc Empty .thread}

private theorem Least.final_wait (z : Least S t ⟨n,.reserve⟩) (w : Waiting S t i p a b)
    (v : Witness S.H t i ⟨n,.reserve⟩) :
    (ln t = 0 → 5 < p) ∧ ∃ u, a =
      ⟨[.meet t.1 (wp t) full (index S.H t n)],.read .weak (.wait (.reached 33)) u⟩ := by
  obtain ⟨r,hr,y,q,rfl⟩ := v.effect
  obtain ⟨j,hit,block⟩ := blocks_at w hr
  by_cases zero : ln t = 0
  · rcases p with _|_|_|_|_|_|_|p <;> rcases j with _|_|j <;>
      simp [Tree.met,Tree.allocTail,zero] at hit
    all_goals subst a
    · cases block
    · exact (z.no_reached rfl w rfl (.inl rfl)).elim
    · rcases History.allocator_at hr w.past
          (m := index S.H t n) (o := ⟨118,Nat.pair 512 (adr 229648)⟩)
          (ins := y.ins) ⟨0,0,rfl⟩ (.inl rfl) with ⟨hw,⟨m,_⟩|⟨_,e⟩⟩|⟨_,e,_⟩
      · change (S.H.runs t)[i]? = some ⟨Tree.met t (index S.H t n) 118
          (Nat.pair 512 (adr 229648)) false y ++
          Tree.allocTail t (index S.H t n) y q (rectangle t.1 0 128 512),[]⟩ at hr
        rw [m] at hr
        exact (no_room w hr hw zero).elim
      · contradiction
      · contradiction
    · cases block
    · cases block
    · cases block
    · exact ⟨fun _ => by decide,_,rfl⟩
  · rcases p with _|_|_|p <;> rcases j with _|_|j <;>
      simp [Tree.met,Tree.allocTail,zero] at hit
    all_goals subst a
    · cases block
    · exact (z.no_reached rfl w rfl (.inl rfl)).elim
    · exact ⟨fun h => (zero h).elim,_,rfl⟩

theorem Least.extra (z : Least S t ⟨n,.reserve⟩) :
    Warp.Extra S.G S.D (.meet t.1 (wp t) full (index S.H t n)) := by
  let u : Thread k := (t.1,⟨32*(wp t),by
    have := t.2.isLt
    unfold wp
    omega⟩)
  have hc : u.1 = t.1 := rfl
  have hw : wp u = wp t := by simp [wp,u]
  have zero : ln u = 0 := by simp [ln,u]
  obtain ⟨mem,hm⟩ := warpPartner z.mem rfl hc hw
  rw [← hc,← hw,← hm]
  rcases z.status hc mem le_rfl with ⟨i,here,w⟩|⟨_,i,p,a,b,waiter,w⟩
  · obtain ⟨r,hr,y,q,rfl⟩ := w.effect
    obtain ⟨e,he⟩ := here i le_rfl (p := 5) (q := 0)
      (z := .acc ⟨[.meet u.1 (wp u) full (index S.H u n)],
        .rmw .weak .rendezvousArrive none (y.own 5)⟩)
      (by rw [own_at hr]; simp [Tree.met,Tree.allocTail,zero])
    exact ⟨e.val,_,_,5,_,_,e.property,by decide,S.sub.own_iff.mp he⟩
  · have later := ((z.peer mem ⟨_,_,_,_,waiter,w⟩).final_wait waiter w).1 zero
    obtain ⟨r,hr,y,q,rfl⟩ := w.effect
    change (S.runs u)[i]? = some _ at hr
    obtain ⟨e,he⟩ := waiter.before (.inr ⟨rfl,later⟩) (n := 0)
      (z := .acc ⟨[.meet u.1 (wp u) full (index S.H u n)],
        .rmw .weak .rendezvousArrive none (y.own 5)⟩)
      (by rw [own_at hr]; simp [Tree.met,Tree.allocTail,zero])
    exact ⟨e.val,_,_,5,_,_,e.property,by decide,S.sub.own_iff.mp he⟩

theorem Least.no_reserve (z : Least S t ⟨n,.reserve⟩) : False := by
  obtain ⟨i,p,a,b,w,v⟩ := z.stuck
  obtain ⟨u,eq⟩ := (z.final_wait w v).2
  exact z.no_reached rfl w eq (.inr ⟨rfl,z.extra⟩)

end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.Least.no_reserve
