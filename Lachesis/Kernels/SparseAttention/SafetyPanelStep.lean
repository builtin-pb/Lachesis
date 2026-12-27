import Kernels.SparseAttention.MemoryInputGather

/-! # The first visit after a panel is sent

A main-stage byte cannot be needed again until three flat tiles
after the final tile of the row. The next query uses the *second*
stage of its row, whose first tile cannot be two tiles later. -/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {s t : Thread k}
    {r p I b m n z c g B : Nat} {e y : H.E}

private theorem located (a : Traffic H c z y b m) (home : s.1.val = c) :
    ∃ u q J, Visit k s.1 0 0 (tasks k H.runs s.1) u q J ∧ J ≤ b/8 ∧
      b/8 < J+tiles k u ∧ (b%8 ≤ 1 → J=b/8) := by
  have lift {f : Thread k} {r p I} (x : Place H c z y f r p I) :
      Visit k s.1 0 0 (tasks k H.runs s.1) r p I := by
    rw [show s.1=f.1 from Fin.ext (home.trans x.cta.symm)]
    exact x.visit
  cases a with
  | @query _ _ r _ _ _ _ q =>
    have := two_le_tiles k r
    exact ⟨_,_,_,lift q.toPlace,by omega⟩
  | gather q | rope q =>
    have := q.tile
    exact ⟨_,_,_,lift q.toPlace,by omega⟩
  | @sample _ _ r _ _ _ _ _ _ q =>
    have := two_le_tiles k r
    refine ⟨_,_,_,lift q.toPlace,?_⟩
    cases q.site <;> omega

private theorem following {w q J : Nat}
    (v : Visit k s.1 0 0 (tasks k H.runs s.1) r p I) (endAt : B+1=I+tiles k r)
    (u : Visit k s.1 0 0 (tasks k H.runs s.1) w q J) (late : B+1 < J+tiles k w) :
    ∃ y, Visit k s.1 0 0 (tasks k H.runs s.1) y (p+1) (B+1) := by
  obtain ⟨y,p',L,j,v',hj,eq⟩ := u.priorTile (Nat.zero_le (B+1)) late
  have next : p < p' ∧ L=B+1 := by
    rcases v.compare v' with ⟨_,rfl,_⟩|before|after <;> omega
  obtain ⟨u,D,prev,ep⟩ := consecutive v' (by omega)
  have hp : p' = p+1 := by
    have := two_le_tiles k u
    rcases v.compare prev with ⟨_,rfl,_⟩|before|after <;> omega
  rw [← hp,← next.2]
  exact ⟨_,v'⟩

set_option maxHeartbeats 650000 in
theorem Traffic.nextPanel (a : Traffic H c z y b m) (home : s.1.val = c)
    (v : Visit k s.1 0 0 (tasks k H.runs s.1) r p I) (endAt : B+1=I+tiles k r)
    (stage : z/65536 = B%3) (lt : 8*B+4 < b) :
    (∃ w, Visit k s.1 0 0 (tasks k H.runs s.1) w (p+1) (B+1)) ∧
      B+3 ≤ b/8 ∧ time (B+2)+144 < m := by
  obtain ⟨w,q,J,u,lo,last,query⟩ := located a home
  have runs := a.main (by omega) home
  have late : B+1 ≤ b/8 := by omega
  obtain ⟨w',later⟩ := following v endAt u (by omega)
  refine ⟨⟨_,later⟩,?_⟩
  have far : B+3 ≤ b/8 := by
    have := two_le_tiles k w'
    rcases runs with ⟨one,_,_⟩|other
    · have := query one
      have cmp := later.compare u
      omega
    · omega
  refine ⟨far,?_⟩
  rcases runs with ⟨_,_,eq⟩|⟨_,_,eq⟩|⟨_,_,eq|⟨a,_,j,_,at_,eq⟩⟩
  all_goals rw [eq]; first | unfold time; omega | unfold Job.pv time; split <;> omega

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.Traffic.nextPanel
