import Kernels.SparseAttention.HangSeats

/-! # Same-tile dependencies of the score and product phases -/

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c : Fin k.nctas}
  {n j h : Nat} {z : Job}

theorem rotarySupply (hz : z ∈ work k H.runs c) (hj : j < tiles k z.r) :
    Supplied H c (time (z.I+j)+136) 229536 (z.I+j+1) := by
  intro seat hs _
  have lt : seat < 64 := simple_required hs (by decide)
  obtain ⟨u,hc,hu⟩ := at_lane H c (x := 320+seat) (by omega)
  rw [show seat = u.2.val-320 by omega]
  exact ⟨u,_,z,hc,by omega,hz,.rotaryFull (by unfold wp; omega) hj⟩

theorem mainSupply (hz : z ∈ work k H.runs c) (hj : j < tiles k z.r) (hh : h < 2) :
    Supplied H c (time (z.I+j)+140+2*h) (229488+16*((z.I+j)%3)+8*h) ((z.I+j)/3+1) := by
  intro seat hs _
  rcases hs with zero | ⟨_,_,r,x,tile,slot⟩
  · unfold baseSeats at zero
    have := show seat = 0 by split_ifs at zero <;> omega
    subst seat
    obtain ⟨u,hc,hu⟩ := issuing H c
    exact ⟨u,_,z,hc,by omega,hz,.mainAnn hu hj hh⟩
  · have same : z.r = r ∧ j = x :=
      AtTile.unique (r := z.r) (j := j) ⟨z.p,z.I,on_job hz,hj,by omega⟩ tile

    obtain ⟨rfl,rfl⟩ := same
    obtain ⟨a,ha,v,hv,rfl⟩ := slot
    obtain ⟨u,hc,g,eq⟩ := group H c ha
    rw [← eq] at hv ⊢
    refine ⟨u,_,z,hc,?_,hz,.box g hj hh hv⟩
    split at hv <;> omega

theorem pSupply (hz : z ∈ work k H.runs c) (hj : j < tiles k z.r) :
    Supplied H c (z.pv k j) 229552 (z.I+j+1) := by
  intro seat hs _
  have lt : seat < 128 := simple_required hs (by decide)
  obtain ⟨u,hc,hu⟩ := at_lane H c (x := seat) (by omega)
  rw [← hu]
  refine ⟨u,_,z,hc,?_,hz,.pFull (by unfold wp; omega) hj⟩
  unfold Job.pv time
  split <;> omega

theorem scoresSupply (hz : z ∈ work k H.runs c) (hj : j < tiles k z.r) :
    Supplied H c (time (z.I+j)+201) (229432+8*((z.I+j)%3)) ((z.I+j)/3+1) := by
  intro seat hs _
  have lt := simple_required hs (by omega)
  unfold baseSeats at lt
  have : seat = 0 := by split_ifs at lt <;> omega
  subst seat
  obtain ⟨u,hc,h⟩ := issuing H c
  exact ⟨u,_,z,hc,by omega,hz,.scoreFull h hj⟩

theorem maskSupply (hz : z ∈ work k H.runs c) (hj : j < tiles k z.r) :
    Supplied H c (time (z.I+j)+202) (229576+8*((z.I+j)%3)) ((z.I+j)/3+1) := by
  intro seat hs _
  have lt := simple_required hs (by omega)
  unfold baseSeats at lt
  have : seat < 8 := by split_ifs at lt <;> omega
  obtain ⟨u,hc,hu⟩ := at_lane H c (x := 288+seat) (by omega)
  have hl : ln u = seat := by unfold ln; omega
  rw [← hl]
  exact ⟨u,_,z,hc,by omega,hz,.maskFull (by unfold wp; omega) (by omega) hj⟩

theorem receivedSupply (hz : z ∈ work k H.runs c) (hj : j < tiles k z.r) :
    Supplied H c (z.receive k j) (229464+8*((z.I+j)%3)) ((z.I+j)/3+1) := by
  intro seat hs _
  have lt := simple_required hs (by omega)
  unfold baseSeats at lt
  have : seat = 0 := by split_ifs at lt <;> omega
  subst seat
  obtain ⟨u,hc,h⟩ := issuing H c
  refine ⟨u,_,z,hc,?_,hz,.pvDone h hj⟩
  unfold Job.pv Job.receive
  split <;> omega

end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.mainSupply
