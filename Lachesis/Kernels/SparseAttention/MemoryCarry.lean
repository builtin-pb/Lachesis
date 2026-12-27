import Kernels.SparseAttention.MemorySweep

/-! # Shared traffic reported to a waiter -/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
  {r p I i j g c z n m o b l h u : Nat} {e x w y q : H.E}
  {S : Cursor} {op : AsyncOp} {v v' : Val} {A B : Job}

theorem Traffic.carry (O : Order H) (he : (k.prog d).Executes H.runs H.X)
    (F : Fences H) (a : Traffic H c z e b m)
    (same : s.1.val = c) (hw : Issuer s)
    (box : 229416 ≤ o ∧ o < 229488)
    (hz : A ∈ work k H.runs s.1) (give : Pulse s A (Progress.give l o p 0))
    (pre : H.X.Writes e → ∃ u h, (u = 229400 ∨ u = 229408 ∨ u = 229536 ∨ u = 229552) ∧
      Pulse s A (Progress.wait (l-1) u h))
    (meet : s.1 = t.1)
    (tick : H.AtTick t j (.wait o (p+1)))
    (ew : H.X.ev w = .own t (t,j) 1 (CLC.waited t.1 o (p+1) v))
    (early : m < l) : H.X.BaseCause e w := by
  have cell : Bank.Cell o := by unfold Bank.Cell;omega
  obtain ⟨i,x,y,_,site,head,unit,sync⟩ := O.commit meet box hz give tick ew
  by_cases wr : H.X.Writes e
  · obtain ⟨_,_,valid,prev⟩ := pre wr
    exact (a.ready O he F wr).relay O F same hw valid cell hz give prev site meet tick head unit ew early
  cases a with
  | sample a =>
    exact (a.report O same hw cell hz give site head unit early).reach.path
      (sync.base (by rintro ⟨_,_,_,_,h⟩;cases unit.symm.trans h) (not_restrictedFence_acc ew))
  | query a | gather a | rope a => exact (wr a.body.written).elim

theorem Traffic.untilPV (a : Traffic H c z e b m)
    {C : Fin k.nctas} (home : C.val = c) (hz : A ∈ work k H.runs C)
    (hj : j < tiles k A.r) (low : z < 196608)
    (le : b ≤ 8*(A.I+j)+3) : m < A.pv k j+1 := by
  rcases a.main low home with ⟨_,_,time_⟩|⟨_,_,time_⟩|⟨_,_,time_|⟨y,hy,u,hu,eq,rfl⟩⟩
  · unfold Job.pv;unfold time at *;split <;> omega
  · unfold Job.pv;unfold time at *;split <;> omega
  · unfold Job.pv;unfold time at *;split <;> omega
  · rcases lt_or_eq_of_le (show y.I+u ≤ A.I+j by omega) with before|same
    · unfold Job.pv time;split_ifs <;> omega
    have cmp := (on_job hz).compare (on_job hy)
    have eqA : A = y := by
      cases A;cases y;simp only at *; congr 1 <;> omega
    subst y
    obtain rfl := Nat.add_left_cancel same
    omega

theorem Traffic.pv (O : Order H) (he : (k.prog d).Executes H.runs H.X)
    (F : Fences H) (a : Traffic H c z e b m) (same : t.1.val = c)
    (hz : A ∈ work k H.runs t.1) (hj : j < tiles k A.r)
    (tick : H.AtTick t i (pvMark (A.I+j)))
    (ew : H.X.ev w = .own t (t,i) 1 (CLC.waited t.1 (229464+8*((A.I+j)%3))
      ((A.I+j)/3+1) v))
    (low : z < 196608) (le : b ≤ 8*(A.I+j)+3) : H.X.BaseCause e w := by
  obtain ⟨s,hc,hw⟩ := issuing H t.1
  have hs : A ∈ work k H.runs s.1 := hc.symm ▸ hz
  refine a.carry O he F (by rw [hc,same]) hw (by omega) hs (.pvDone hw hj)
    (fun _ => ?_) hc tick ew (a.untilPV same hz hj low le)
  exact ⟨_,_,.inr (.inr (.inr rfl)),.pReady hw hj⟩

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.Traffic.pv
