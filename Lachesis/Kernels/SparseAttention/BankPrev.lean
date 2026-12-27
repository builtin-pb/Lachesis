import Kernels.SparseAttention.BankUnique

/-! # The preceding wait on a reused word

The previous physical use can belong to an earlier row. For the
three-stage rings, stepping back by three tiles preserves the offset. -/

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {i j o p n m : Nat} {z : Job} {c : Fin k.nctas}

theorem prevRow (hz : z ∈ work k H.runs c) (pos : 0 < z.p) :
    ∃ y ∈ work k H.runs c, y.p+1 = z.p ∧ y.I+tiles k y.r = z.I := by
  obtain ⟨r,I,v,e⟩ := consecutive (on_job hz) pos
  exact ⟨⟨r,z.p-1,I⟩,on_route v,by simp;omega,e⟩

theorem tileAt (hz : z ∈ work k H.runs c) (hj : j < tiles k z.r) (hi : i ≤ z.I+j) :
    ∃ y ∈ work k H.runs c, ∃ x < tiles k y.r, y.I+x = i := by
  obtain ⟨r,p,I,x,v,hx,eq⟩ := (on_job hz).priorTile (Nat.zero_le i) (by omega)
  exact ⟨⟨r,p,I⟩,on_route v,x,hx,eq⟩

def Previous (H : History k d) (t : Thread k) (n o p : Nat) :=
  ∃ y ∈ work k H.runs t.1, ∃ m < n, Pulse t y (wait m o (p-1))
set_option maxHeartbeats 2400000 in
theorem Pulse.previous (hz : z ∈ work k H.runs t.1) (w : Pulse t z (wait n o p))
    (cell : Bank.Cell o) (pos : 2 ≤ p) : Previous H t n o p := by
  have lo := cell.2
  cases w with
  | response | accept => omega
  | rotaryStart hw =>
    obtain ⟨y,hy,eq,el⟩ := prevRow hz (by omega)
    have := two_le_tiles k y.r
    have := two_le_tiles k z.r
    unfold Previous
    rw [show z.p+1-1=y.p+1 by omega]
    refine ⟨y,hy,_,?_,.rotaryStart hw⟩
    unfold time
    omega
  | storeFree hw =>
    obtain ⟨y,hy,eq,el⟩ := prevRow hz (by omega)
    have := two_le_tiles k y.r
    have := two_le_tiles k z.r
    unfold Previous
    rw [show z.p+1-1=y.p+1 by omega]
    refine ⟨y,hy,_,?_,.storeFree hw⟩
    unfold time
    split_ifs <;> omega
  | qFree hw =>
    obtain ⟨y,hy,eq,el⟩ := prevRow hz (by omega)
    have := two_le_tiles k y.r
    have := two_le_tiles k z.r
    unfold Previous
    rw [show z.p+1-1=y.p+1 by omega]
    refine ⟨y,hy,_,?_,.qFree hw⟩
    unfold time
    omega
  | ropeReady hw =>
    obtain ⟨y,hy,eq,el⟩ := prevRow hz (by omega)
    have := two_le_tiles k y.r
    have := two_le_tiles k z.r
    unfold Previous
    rw [show z.p+1-1=y.p+1 by omega]
    refine ⟨y,hy,_,?_,.ropeReady hw⟩
    unfold time
    omega
  | qReady hw =>
    obtain ⟨y,hy,eq,el⟩ := prevRow hz (by omega)
    have := two_le_tiles k y.r
    have := two_le_tiles k z.r
    unfold Previous
    rw [show z.p+1-1=y.p+1 by omega]
    refine ⟨y,hy,_,?_,.qReady hw⟩
    unfold time
    omega
  | qStart hw =>
    obtain ⟨y,hy,eq,el⟩ := prevRow hz (by omega)
    have := two_le_tiles k y.r
    have := two_le_tiles k z.r
    unfold Previous
    rw [show z.p+1-1=y.p+1 by omega]
    refine ⟨y,hy,_,?_,.qStart hw⟩
    unfold time
    omega
  | finished hw =>
    obtain ⟨y,hy,eq,el⟩ := prevRow hz (by omega)
    have := two_le_tiles k y.r
    have := two_le_tiles k z.r
    unfold Previous
    rw [show z.p+1-1=y.p+1 by omega]
    refine ⟨y,hy,_,?_,.finished hw⟩
    unfold Job.endTile time
    omega
  | @maskFree j hw hl hj =>
    obtain ⟨y,hy,x,hx,eq⟩ := tileAt hz hj (Nat.sub_le (z.I+j) 3)
    unfold Previous
    rw [show (z.I+j)%3 = (y.I+x)%3 by omega,show (z.I+j) / 3-1 = (y.I+x) / 3 by omega]
    refine ⟨y,hy,_,?_,.maskFree hw hl hx⟩
    unfold time
    omega
  | @rotaryFree j hw hj =>
    obtain ⟨y,hy,x,hx,eq⟩ := tileAt hz hj (Nat.sub_le (z.I+j) 1)
    unfold Previous
    rw [show (z.I+j)-1 = (y.I+x) by omega]
    refine ⟨y,hy,_,?_,.rotaryFree hw hx⟩
    unfold time
    omega
  | @mainFree j hw hj =>
    obtain ⟨y,hy,x,hx,eq⟩ := tileAt hz hj (Nat.sub_le (z.I+j) 3)
    unfold Previous
    rw [show (z.I+j)%3 = (y.I+x)%3 by omega,show (z.I+j) / 3-1 = (y.I+x) / 3 by omega]
    refine ⟨y,hy,_,?_,.mainFree hw hx⟩
    unfold time
    omega
  | @scoreFree j hw hj =>
    obtain ⟨y,hy,x,hx,eq⟩ := tileAt hz hj (Nat.sub_le (z.I+j) 1)
    unfold Previous
    rw [show (z.I+j)-1 = (y.I+x) by omega]
    refine ⟨y,hy,_,?_,.scoreFree hw hx⟩
    unfold time
    omega
  | @rotaryReady j hw hj =>
    obtain ⟨y,hy,x,hx,eq⟩ := tileAt hz hj (Nat.sub_le (z.I+j) 1)
    unfold Previous
    rw [show (z.I+j) + 1-1 = (y.I+x) + 1 by omega]
    refine ⟨y,hy,_,?_,.rotaryReady hw hx⟩
    unfold time
    omega
  | @mainReady j h hw hj hh =>
    obtain ⟨y,hy,x,hx,eq⟩ := tileAt hz hj (Nat.sub_le (z.I+j) 3)
    unfold Previous
    rw [show (z.I+j)%3 = (y.I+x)%3 by omega,show (z.I+j) / 3 + 1-1 = (y.I+x) / 3 + 1 by omega]
    refine ⟨y,hy,_,?_,.mainReady hw hx hh⟩
    unfold time
    omega
  | @pReady j hw hj =>
    obtain ⟨y,hy,x,hx,eq⟩ := tileAt hz hj (Nat.sub_le (z.I+j) 1)
    unfold Previous
    rw [show (z.I+j) + 1-1 = (y.I+x) + 1 by omega]
    refine ⟨y,hy,_,?_,.pReady hw hx⟩
    unfold Job.pv time
    split_ifs <;> omega
  | @scores j hw hj =>
    obtain ⟨y,hy,x,hx,eq⟩ := tileAt hz hj (Nat.sub_le (z.I+j) 3)
    unfold Previous
    rw [show (z.I+j)%3 = (y.I+x)%3 by omega,show (z.I+j) / 3 + 1-1 = (y.I+x) / 3 + 1 by omega]
    refine ⟨y,hy,_,?_,.scores hw hx⟩
    unfold time
    omega
  | @mask j hw hj =>
    obtain ⟨y,hy,x,hx,eq⟩ := tileAt hz hj (Nat.sub_le (z.I+j) 3)
    unfold Previous
    rw [show (z.I+j)%3 = (y.I+x)%3 by omega,show (z.I+j) / 3 + 1-1 = (y.I+x) / 3 + 1 by omega]
    refine ⟨y,hy,_,?_,.mask hw hx⟩
    unfold time
    omega
  | @received j hw hj =>
    obtain ⟨y,hy,x,hx,eq⟩ := tileAt hz hj (Nat.sub_le (z.I+j) 3)
    unfold Previous
    rw [show (z.I+j)%3 = (y.I+x)%3 by omega,show (z.I+j) / 3 + 1-1 = (y.I+x) / 3 + 1 by omega]
    refine ⟨y,hy,_,?_,.received hw hx⟩
    unfold Job.receive time
    split_ifs <;> omega

end Lachesis.SparseAttention.Progress
