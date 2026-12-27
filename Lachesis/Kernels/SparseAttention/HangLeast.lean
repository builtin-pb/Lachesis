import Kernels.SparseAttention.HangCollect
import Kernels.SparseAttention.GuideProgram

/-! # A minimum-rank pending wait

If a CTA is active, every lane has either performed its whole schedule
or is stopped at a checkpoint. Every lower-ranked checkpoint has been
performed, and checkpoints of equal rank have at least been reached. -/

namespace Lachesis.SparseAttention.Progress
open Front Stall

variable {k : KLaunch} {d : KDecoded} {S : Stall k d} {t u : Thread k}
  {i p : Nat} {a : Access Loc Empty .thread} {b : S.E} {x y : Point}

def Done (S : Stall k d) (t : Thread k) (x : Point) :=
  ∃ i, S.H.Here t i ∧ Witness S.H t i x

def Pending (S : Stall k d) (t : Thread k) (x : Point) :=
  ∃ i p a b, Waiting S t i p a b ∧ Witness S.H t i x

private theorem stopped (waiter : Waiting S t i p a b) :
    ∃ x, x ∈ itinerary S.H t ∧ Pending S t x ∧
      ∀ y ∈ itinerary S.H t, y.rank < x.rank → Done S t y := by
  obtain ⟨_,script⟩ := S.H.scripts t
  obtain ⟨ts,m,act,next,v,pre,hr,node⟩ := waiter.atNode script
  obtain ⟨ps,qs,plan,c,course⟩ := cut pre (List.getElem?_eq_some_iff.mp hr).1.le
  have blocks : ∃ j, Blocks v.recd p j a := by
    obtain ⟨j,hj⟩ := waiter.own
    rw [own_at hr] at hj
    exact ⟨_,hj,waiter.blocks⟩
  cases course with
  | step pt rule cont =>
    obtain ⟨j,hj⟩ := blocks
    have emitted := rule.effect _ _ _ node.2.2.2 (.inr ⟨_,_,_,hj⟩)

    cases pt with
    | none => exact (Dry.off emitted hj).elim
    | some x =>
      rename_i rest
      change itinerary S.H t = ps ++ x :: rest at plan
      refine ⟨x,by rw [plan]; simp,⟨i,p,a,b,waiter,?_⟩,?_⟩
      · refine c.witness plan hr emitted ?_
        intro op hop
        exact ⟨ts,m,act,next,v,pre.path,hr,node,rule.tick.trans hop⟩
      · intro y hy earlier
        apply c.served
        rw [← prior_split plan]
        exact List.mem_filter.mpr ⟨hy,decide_eq_true earlier⟩

structure Least (S : Stall k d) (t : Thread k) (x : Point) : Prop where
  mem : x ∈ itinerary S.H t
  stuck : Pending S t x
  minimal : ∀ u y, y ∈ itinerary S.H u → Pending S u y → x.rank ≤ y.rank

theorem least (S : Stall k d) : ∃ t x, Least S t x := by
  classical
  let P (n : Nat) := ∃ t x, x ∈ itinerary S.H t ∧ Pending S t x ∧ x.rank = n
  have ex : ∃ n, P n := by
    obtain ⟨t,_,_,_,_,w⟩ := S.some_wait
    obtain ⟨x,mem,pend,_⟩ := stopped w
    exact ⟨_,t,x,mem,pend,rfl⟩
  obtain ⟨t,x,mem,pend,eq⟩ := Nat.find_spec ex
  exact ⟨t,x,mem,pend,fun u y hy py =>
    eq.le.trans (Nat.find_min' ex ⟨u,y,hy,py,rfl⟩)⟩

private theorem unique {ps : List Point} (ord : ps.Pairwise (fun x y => x.rank < y.rank))
    (hx : x ∈ ps) (hy : y ∈ ps) (eq : x.rank = y.rank) : x = y := by
  induction ps with
  | nil => cases hx
  | cons z zs ih =>
    obtain ⟨start,tail⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp hx with ex|hx <;> rcases List.mem_cons.mp hy with ey|hy
    · exact ex.trans ey.symm
    · exact ((ne_of_lt (start _ hy)) ((congrArg Point.rank ex.symm).trans eq)).elim
    · exact ((ne_of_lt (start _ hx)) ((congrArg Point.rank ey.symm).trans eq.symm)).elim
    · exact ih tail hx hy

theorem Least.status (z : Least S t x) (hc : u.1 = t.1) (hy : y ∈ itinerary S.H u)
    (le : y.rank ≤ x.rank) : Done S u y ∨ y.rank = x.rank ∧ Pending S u y := by
  by_cases hw : ∃ i p a b, Waiting S u i p a b
  · obtain ⟨_,_,_,_,w⟩ := hw
    obtain ⟨v,mem,pend,earlier⟩ := stopped w
    have low := z.minimal u v mem pend
    rcases lt_or_eq_of_le (le.trans low) with lt|eq
    · exact .inl (earlier _ hy lt)
    have same := unique (ordered S.H u) hy mem eq
    exact .inr ⟨by omega,same.symm ▸ pend⟩

  obtain ⟨_,_,_,_,waiter,_⟩ := z.stuck
  obtain ⟨_,script⟩ := S.H.scripts u
  obtain ⟨_,_,pre⟩ := finished waiter.active hc script (fun i p a b w => hw ⟨i,p,a,b,w⟩)
  obtain ⟨as,bs,plan,c,course⟩ := cut pre le_rfl
  cases course
  rw [plan,List.append_nil] at hy
  exact .inl (c.served y hy)

theorem Least.earlier (z : Least S t x) (hc : u.1 = t.1) (hy : y ∈ itinerary S.H u)
    (lt : y.rank < x.rank) : Done S u y :=
  (z.status hc hy lt.le).resolve_right fun h => lt.ne h.1

end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.least
#print axioms Lachesis.SparseAttention.Progress.Least.status
