import Kernels.SparseAttention.SafetyPanelStep
import Kernels.SparseAttention.MemoryInputQuery

/-! # Releasing a sent output panel for another input -/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {s t : Thread k}
    {r p I b m n z c g B : Nat} {e y : H.E}

def Drained (H : History k d) (s : Thread k) (p : Nat) (y : H.E) :=
  ∃ i a v, H.AtTick s i (.arrive 229560 p s.2) ∧
    H.X.ev a = .own s (s,i) 0 (Mma.arrival s.1 229560 v) ∧ H.X.BasePath a y

open private releases from Kernels.SparseAttention.MemoryRelease in
private theorem thruP {i : Nat} {w : H.E} {v : Val}
    (O : Order H) (he : (k.prog d).Executes H.runs H.X)
    (hw : wp s < 4) (same : s.1=t.1)
    (vis : Visit k s.1 0 0 (tasks k H.runs s.1) r p I)
    (tick : H.AtTick t i (.wait 229552 (I+1)))
    (wait : H.X.ev w = .own t (t,i) 1 (CLC.waited t.1 229552 (I+1) v))
    (tail : H.X.BasePath w y) : Drained H s p y := by
  have h0 : 0 < tiles k r := lt_of_lt_of_le (by decide) (two_le_tiles k r)
  have job := on_route vis
  have pulse := Pulse.pFull (z := ⟨r,p,I⟩) hw h0
  obtain ⟨_,_,_,atP,ev,sync⟩ :=
    O.release same (by omega) job pulse tick wait
  obtain ⟨j,lt,tick'⟩ := O.clock.behind atP
    (O.clock.at_rank atP (by simp [Bank.Cell,MbOp.offset]) job pulse)
    job (.drain hw) (by simp [Bank.Cell,MbOp.offset]) (by simp only [Nat.add_zero];omega)
  obtain ⟨_,x,hr,eq⟩ := releases O.clock tick' (by omega)
  have at_ : ownAt H.runs s j 0 0 = some (Mma.arrival s.1 229560 x) := by
    rw [own_at hr,eq];rfl
  obtain ⟨a,ea⟩ := he.own_event at_
  have before := (CausalPo.ordinary (H.po ea ev (.inl lt))
    (by rw [tcgen05,ea];rfl) (by rw [tcgen05,ev];rfl)).base
  have cross := sync.base (not_restrictedFence_acc ev) (not_restrictedFence_acc wait)
  exact ⟨_,_,_,tick',ea,before.trans (cross.trans tail)⟩

theorem Traffic.drained (O : Order H) (he : (k.prog d).Executes H.runs H.X)
    (a : Traffic H c z y b m) (hw : wp s < 4) (home : s.1.val = c)
    (vis : Visit k s.1 0 0 (tasks k H.runs s.1) r p I)
    (low : z < 196608) (gap : I+2 ≤ b/8) (before : time (I+1)+144 < m) :
    Drained H s p y := by
  have job {u : Thread k} (same : u.1.val=c) :
      (⟨r,p,I⟩ : Job) ∈ work k H.runs u.1 := by
    rw [show u.1=s.1 from Fin.ext (same.trans home.symm)]
    exact on_route vis
  have h0 : 0 < tiles k r := lt_of_lt_of_le (by decide) (two_le_tiles k r)
  have cell : Bank.Cell 229552 := by unfold Bank.Cell;decide
  cases a with
  | query dst =>
    obtain ⟨_,lt,site⟩ := dst.before O.clock cell (job dst.cta) (.pReady dst.issuer h0)
      (by dsimp only [Job.pv];unfold time;split <;> omega)
    obtain ⟨_,head,path⟩ := fill_path dst.body
    obtain ⟨_,_,ew⟩ := wait_of O.clock site head lt
    exact thruP O he hw (Fin.ext (home.trans dst.cta.symm)) vis site ew
      ((waited ew head (by rw [tcgen05,head];rfl) lt).trans path)
  | sample dst =>
    obtain ⟨_,head,path⟩ := dst.path
    obtain ⟨_,_,_,tick,ew,base⟩ := dst.stamp.acquire O.clock dst.enter dst.site.seen
      head dst.site.tc cell (job dst.cta) (.pReady dst.issuer h0)
      (by simp only [Job.pv,Nat.add_zero];split <;> omega)
    exact thruP O he hw (Fin.ext (home.trans dst.cta.symm)) vis tick ew (base.trans path)
  | gather dst =>
    obtain ⟨_,_,_,site,ew,path⟩ := dst.acquire O.clock (o := 229560)
      (by unfold Bank.Cell;decide) (job dst.cta) (.storeFree dst.warp)
      (by dsimp only [time];split <;> omega)
    obtain ⟨_,_,_,at_,ea,sync⟩ := O.release (Fin.ext (home.trans dst.cta.symm))
      (by omega) (on_route vis) (.drain hw) site ew
    exact ⟨_,_,_,at_,ea,(sync.base (not_restrictedFence_acc ea)
      (not_restrictedFence_acc ew)).trans path⟩
  | rope dst => exact ((not_le_of_gt low) dst.region.1).elim

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.Traffic.drained
