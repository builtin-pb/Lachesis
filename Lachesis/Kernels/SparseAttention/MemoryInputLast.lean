import Kernels.SparseAttention.MemoryInputQuery

/-! # Last score and PV handoffs before query recycling -/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
    {r p I i j g c z n m o b l h u : Nat} {e x w y q : H.E}
    {S : Cursor} {op : AsyncOp} {v : Val} {A B : Job} {rot : Bool}

private theorem previous (dst : Query H c z y t n r p I rot i) (pos : 0 < I) :
    ∃ A ∈ work k H.runs t.1, ∃ j < tiles k A.r, A.I+j+1 = I ∧ j+1 = tiles k A.r := by
  have hz := on_route dst.visit
  obtain ⟨A,hA,j,lt,eq⟩ := tileAt hz (j := 0)
    (show 0 < tiles k r by have := two_le_tiles k r;omega) (Nat.sub_le I 1)
  have := (on_job hA).compare dst.visit
  exact ⟨A,hA,j,lt,by omega,by omega⟩

private theorem beforeFinal (O : Order H) (he : (k.prog d).Executes H.runs H.X) (F : Fences H)
    (a : Traffic H c z e b m) (no : ¬H.X.Writes e)
    (same : s.1.val = c) (hw : wp s < 4) (hz : A ∈ work k H.runs s.1)
    (hj : j < tiles k A.r) (last : j+1 = tiles k A.r)
    (site : H.AtTick s l (.arrive 229552 (A.I+j) s.2))
    (ea : H.X.ev x = .own s (s,l) 0 (Mma.arrival s.1 229552 v))
    (lt : b < 8*(A.I+j+1))
    (stage : z < 196608 → z/65536 = (A.I+j+1+1)%3) : H.X.BaseCause e x := by
  have rank := O.clock.at_rank site (by simp [Bank.Cell,MbOp.offset]) hz (.pFull hw hj)
  by_cases low : z < 196608
  · have := two_le_tiles k A.r
    have prev : j-1 < tiles k A.r := by omega
    obtain ⟨i,before,tick⟩ := O.clock.behind site rank hz (.received hw prev)
      (by simp only [Bank.Cell,MbOp.offset];omega)
      (by unfold Job.receive time;split <;> omega)
    obtain ⟨_,_,ew⟩ := wait_of O.clock tick ea before
    have which := stage low
    have bound := a.main low same
    exact (a.pv O he F same hz prev tick ew low (by omega)).path
      (waited ew ea (by rw [tcgen05,ea];rfl) before)
  · obtain ⟨i,before,tick⟩ := O.clock.behind site rank hz (.scores hw hj)
      (by simp only [Bank.Cell,MbOp.offset];omega) (by omega)
    obtain ⟨_,_,ew⟩ := wait_of O.clock tick ea before
    obtain ⟨u,hc,hu⟩ := issuing H s.1
    have onIssuer : A ∈ work k H.runs u.1 := hc.symm ▸ hz
    have early : m < time (A.I+j)+143 := by
      have high := a.high (Nat.le_of_not_gt low)
      unfold time at high ⊢
      split at high <;> omega
    exact (a.carry O he F (by rw [hc,same]) hu (by omega) onIssuer (.scoreFull hu hj)
      (fun h => (no h).elim) hc tick ew early).path (waited ew ea (by rw [tcgen05,ea];rfl) before)

theorem Traffic.toQuery (O : Order H) (he : (k.prog d).Executes H.runs H.X)
    (F : Fences H) (a : Traffic H c z e b m) (dst : Query H c z y t n r p I rot i)
    (lt : b < 8*I) : H.X.Cause e y := by
  by_cases wr : H.X.Writes e
  · exact a.writeQuery O he F dst wr lt
  have sh : Shared H c e := by
    cases a with
    | sample a => exact a.shared
    | query a | gather a | rope a => exact (wr a.body.written).elim
  obtain ⟨A,hA,j,hj,eq,last⟩ := previous dst (by omega)
  obtain ⟨q,before,tick⟩ := dst.before O.clock (o := 229552)
    (by unfold Bank.Cell;omega) hA (.pReady dst.issuer hj)
    (by simp [Job.pv,last,eq])
  obtain ⟨_,head,path⟩ := fill_path dst.body
  obtain ⟨_,_,ew⟩ := wait_of O.clock tick head before
  obtain ⟨s,hc,hs⟩ := at_lane H t.1 (x := 0) (by decide)
  have soft : wp s < 4 := by unfold wp;omega
  have onSoft : A ∈ work k H.runs s.1 := hc.symm ▸ hA
  obtain ⟨_,_,_,site,ea,sync⟩ := O.release hc (by omega) onSoft (.pFull soft hj) tick ew
  have pre := beforeFinal O he F a wr (by rw [hc,dst.cta]) soft onSoft hj last site ea
    (by omega) (by have := dst.region;rw [eq];omega)
  have cross := sync.base (not_restrictedFence_acc ea) (not_restrictedFence_acc ew)
  exact sh.same (sharedFill dst.body) a.hit dst.hit
    (a.ne O.clock (.query dst) lt (.inr dst.body.written))
    (pre.path (cross.trans ((waited ew head (by rw [tcgen05,head];rfl) before).trans path)))

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.Traffic.toQuery
