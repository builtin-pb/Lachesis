import Kernels.SparseAttention.HangSeats

/-! # Reuse of a single word or a three-stage ring across row boundaries -/

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c : Fin k.nctas}
  {i j : Nat} {z : Job}

private theorem earlier (hz : z ∈ work k H.runs c) (hj : j < tiles k z.r) (hi : i ≤ z.I+j) :
    ∃ y ∈ work k H.runs c, ∃ x < tiles k y.r, y.I+x = i := by
  obtain ⟨r,p,I,x,v,hx,eq⟩ := (on_job hz).priorTile (Nat.zero_le i) (by omega)
  exact ⟨⟨r,p,I⟩,on_route v,x,hx,eq⟩

theorem rotaryReuse (hz : z ∈ work k H.runs c) (hj : j < tiles k z.r) :
    Supplied H c (time (z.I+j)+100) 229456 (z.I+j) := by
  intro seat hs hp
  have lt : seat < 1 := simple_required hs (by decide)
  obtain rfl : seat = 0 := by omega
  obtain ⟨y,hy,x,hx,eq⟩ := earlier hz hj (Nat.sub_le (z.I+j) 1)
  obtain ⟨u,hc,h⟩ := issuing H c
  rw [← eq]
  refine ⟨u,_,y,hc,?_,hy,.rotaryDone h hx⟩
  unfold time; omega

theorem scoreReuse (hz : z ∈ work k H.runs c) (hj : j < tiles k z.r) :
    Supplied H c (time (z.I+j)+135) 229544 (z.I+j) := by
  intro seat hs hp
  have lt : seat < 128 := simple_required hs (by decide)
  obtain ⟨y,hy,x,hx,eq⟩ := earlier hz hj (Nat.sub_le (z.I+j) 1)
  obtain ⟨u,hc,hu⟩ := at_lane H c (x := seat) (by omega)
  rw [← eq,← hu]
  refine ⟨u,_,y,hc,?_,hy,.scored (by unfold wp; omega) hx⟩
  unfold time; omega

theorem mainReuse (hz : z ∈ work k H.runs c) (hj : j < tiles k z.r) :
    Supplied H c (time (z.I+j)+101) (229464+8*((z.I+j)%3)) ((z.I+j)/3) := by
  intro seat hs hp
  have lt := simple_required hs (by omega)
  unfold baseSeats at lt
  have : seat = 0 := by split_ifs at lt <;> omega
  subst seat
  obtain ⟨y,hy,x,hx,eq⟩ := earlier hz hj (Nat.sub_le (z.I+j) 3)
  obtain ⟨u,hc,h⟩ := issuing H c
  rw [show (z.I+j)%3 = (y.I+x)%3 by omega,show (z.I+j)/3-1 = (y.I+x)/3 by omega]
  refine ⟨u,_,y,hc,?_,hy,.pvDone h hx⟩
  unfold Job.pv time
  split <;> omega

theorem maskReuse (hz : z ∈ work k H.runs c) (hj : j < tiles k z.r) :
    Supplied H c (time (z.I+j)+100) (229600+8*((z.I+j)%3)) ((z.I+j)/3) := by
  intro seat hs hp
  have lt := simple_required hs (by omega)
  unfold baseSeats at lt
  have : seat < 128 := by split_ifs at lt <;> omega
  obtain ⟨y,hy,x,hx,eq⟩ := earlier hz hj (Nat.sub_le (z.I+j) 3)
  obtain ⟨u,hc,hu⟩ := at_lane H c (x := seat) (by omega)
  rw [show (z.I+j)%3 = (y.I+x)%3 by omega,show (z.I+j)/3-1 = (y.I+x)/3 by omega,← hu]
  refine ⟨u,_,y,hc,?_,hy,.masked (by unfold wp; omega) hx⟩
  unfold time; omega

end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.mainReuse
