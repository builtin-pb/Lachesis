import Kernels.SparseAttention.MemoryInputRead
import Kernels.SparseAttention.MemoryInputNe
import Kernels.SparseAttention.BankPrev

/-! # Returning the shared stage to a gather transfer

A gather on the second tile of a row overwrites the main Q
buffer. Every other reuse of a main slot is protected by PV.
-/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
    {r p I i j g c z n m o b l h u : Nat} {e x w y q : H.E}
    {S : Cursor} {op : AsyncOp} {v v' : Val} {A B : Job}

theorem Gather.acquire (clock : Bank.Clock H)
    (dst : Gather H c z y t n r p I j g i)
    (cell : Bank.Cell o) (hz : A ∈ work k H.runs t.1)
    (seen : Pulse t A (Progress.wait l o h)) (early : l ≤ time (I+j)+101) :
    ∃ q w v, H.AtTick t q (.wait o h) ∧ H.X.ev w = .own t (t,q) 1 (CLC.waited t.1 o h v) ∧
      H.X.BasePath w y := by
  have hi := dst.strip
  have hg := dst.group
  have last := Pulse.box (z := (⟨r,p,I⟩ : Job)) (h := i/4) (v := 4*g+i%4)
    dst.warp (j := j) dst.tile (by omega) (by simp only [dst.active,Bool.false_eq_true,↓reduceIte];omega)
  rw [← Nat.add_assoc (1+16*(wp t-4)) (4*g) (i%4)] at last
  have rank := clock.at_rank dst.stamp (by simp only [Bank.Cell,MbOp.offset,Box.target];omega)
    (on_route dst.visit) last
  obtain ⟨q,lt,tick⟩ := clock.behind dst.stamp rank hz seen cell
    (by simp only;omega)
  obtain ⟨_,head,path⟩ := fill_path dst.body
  obtain ⟨w,v,ew⟩ := wait_of clock tick head lt
  exact ⟨_,_,_,tick,ew,(waited ew head (by rw [tcgen05,head];rfl) lt).trans path⟩

theorem Traffic.row (a : Traffic H c z e b m) (same : t.1.val = c)
    (query : b%8 ≤ 1) : ∃ w p, Visit k t.1 0 0 (tasks k H.runs t.1) w p (b/8) := by
  have fromPlace {s : Thread k} {r p I} (loc : Place H c z e s r p I) (eq : b/8=I) :
      ∃ w p, Visit k t.1 0 0 (tasks k H.runs t.1) w p (b/8) := by
    rw [eq, show t.1=s.1 from Fin.ext (same.trans loc.cta.symm)]
    exact ⟨_,_,loc.visit⟩
  cases a with
  | query a => exact fromPlace a.toPlace (by omega)
  | sample a =>
    cases a.site with
    | copy => exact fromPlace a.toPlace (by omega)
    | _ => omega
  | _ => omega

theorem Traffic.toGather (O : Order H) (he : (k.prog d).Executes H.runs H.X) (F : Fences H)
    (a : Traffic H c z e b m) (dst : Gather H c z y t n r p I j g i)
    (lt : b < 8*(I+j)+2) : H.X.Cause e y := by
  have low := dst.region.1
  have stage := dst.region.2.1
  have win := a.main low dst.cta
  have hz := on_route dst.visit
  refine (a.shared low).same (sharedFill dst.body) a.hit dst.hit
    (a.ne O.clock (.gather dst) lt (.inr dst.body.written)) ?_
  by_cases recent : I+j ≤ b/8+2
  · obtain ⟨q,_,eq⟩ := win.resolve_right (by omega)
    obtain ⟨w,p',vis⟩ := a.row dst.cta q
    have cmp := vis.compare dst.visit
    have := two_le_tiles k w
    have := dst.tile
    have opening : b/8 = I ∧ j = 1 := by omega
    obtain ⟨_,_,_,tick,ew,path⟩ := dst.acquire O.clock (o := 229416)
      (by unfold Bank.Cell;omega) hz (.qFree dst.warp) (by simp only [opening.2];omega)
    obtain ⟨s,hc,hw⟩ := issuing H t.1
    have vis' := dst.visit
    rw [← hc] at vis'
    refine (a.carry O he F (by rw [hc,dst.cta]) hw (by omega) (on_route vis') (.qDone hw)
      (fun _ => ?_) hc tick ew (by simpa only [eq,opening.1] using
        (show time I+94 < time I+95 by omega))).path path
    exact ⟨_,_,.inl rfl,.qReady hw⟩
  · obtain ⟨A,hA,u,hu,eq⟩ := tileAt hz dst.tile (Nat.sub_le (I+j) 3)
    obtain ⟨_,_,_,tick,ew,path⟩ := dst.acquire O.clock
      (o := 229464+8*((I+j)%3)) (by unfold Bank.Cell;omega) hz (.mainFree dst.warp dst.tile) le_rfl
    change H.AtTick t _ (.wait (229464+8*((I+j)%3)) ((I+j)/3)) at tick
    change H.X.ev _ = .own t _ 1 (CLC.waited t.1 (229464+8*((I+j)%3)) ((I+j)/3) _) at ew
    rw [show (I+j)%3=(A.I+u)%3 by omega,show (I+j)/3=(A.I+u)/3+1 by omega] at tick ew
    exact (a.pv O he F dst.cta hA hu tick ew low (by omega)).path path

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.Traffic.toGather
