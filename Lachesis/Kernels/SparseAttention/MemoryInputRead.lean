import Kernels.SparseAttention.MemoryProxy
import Kernels.SparseAttention.MemoryCarry

/-! # An acquired load reaches an input read -/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
    {r p I i j g c z n m o b l h u : Nat} {e x w y q : H.E}
    {S : Cursor} {op : AsyncOp} {v v' : Val} {A B : Job}

theorem Traffic.proxy (a : Traffic H c z e b m) :
    Shared H c e ∨ H.X.proxy e = .generic := by
  cases a with
  | query a | gather a => exact .inl (sharedFill a.body)
  | rope a => exact .inr (genericFill a.body)
  | sample a => exact .inl a.shared

theorem Traffic.untilRead (a : Traffic H c z e b m) (wr : H.X.Writes e)
    (dst : Sample H c z y t n r p I h l S op) (lt : b < h) : m ≤ l := by
  cases a with
  | query a =>
    cases dst.site with
    | copy _ region =>
      unfold queryTime time
      rcases a.region with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> simp only [Bool.false_eq_true,↓reduceIte] <;> split_ifs <;> omega
    | key _ hi _ =>
      refine le_trans ?_ (score_time hi).1
      unfold time;split <;> omega
    | value =>
      dsimp only [Job.pv,time];split_ifs <;> omega
  | rope a =>
    have := a.region
    cases dst.site with
    | copy => unfold queryTime time;split <;> omega
    | key _ hi _ => refine le_trans ?_ (score_time hi).1;unfold time;omega
    | value _ _ _ hr => omega
  | gather a =>
    have hr := a.region
    have hi := a.strip
    cases dst.site with
    | copy => unfold queryTime time;split <;> omega
    | key _ _ reg => unfold scoreTime time;split <;> omega
    | value => dsimp only [Job.pv,time];split <;> omega
  | sample a => exact (a.noWrite wr).elim

theorem Stamp.precedes (O : Order H) (stamp : Stamp H t S l)
    (prior : Prior H t n S)
    (hy : A ∈ work k H.runs t.1) (watch : Pulse t A (Progress.wait m o p))
    (cell : Bank.Cell o) (tick : H.AtTick t i (.wait o p)) (le : m ≤ l) : i < n := by
  obtain ⟨_,hz,a,h,c,last⟩ := stamp
  obtain ⟨j,jn,tag,_⟩ := prior a h
  rcases le.eq_or_lt with rfl|lt
  · cases simultaneous (H := H) hy hz watch last
    exact O.clock.at_unique tag tick cell ▸ jn
  · obtain ⟨u,uj,prev⟩ := O.clock.behind tag (O.clock.at_rank tag c hz last) hy watch cell lt
    exact O.clock.at_unique prev tick cell ▸ uj.trans jn

theorem Traffic.read (O : Order H) (he : (k.prog d).Executes H.runs H.X) (F : Fences H)
    (a : Traffic H c z e b m) (dst : Sample H c z y t n r p I h l S op)
    (wr : H.X.Writes e) (lt : b < h) : H.X.Cause e y := by
  have ready := a.ready O he F wr
  have early := a.untilRead wr dst lt
  obtain ⟨_,hz,o,_,cell,mark,gen,got⟩ := ready.sender t dst.issuer dst.cta
  obtain ⟨_,head,path⟩ := dst.path
  obtain ⟨i,w,v,tick,ew,base⟩ := dst.stamp.acquire O.clock dst.enter dst.site.seen head dst.site.tc
    cell hz mark early
  have first := got i w v tick ew
  have ne : e ≠ y := by rintro rfl; exact dst.noWrite wr
  rcases a.proxy with async|raw
  · exact async.same dst.shared a.hit dst.hit ne (first.path (base.trans path))
  · obtain rfl := gen raw
    exact afterRight F dst.cta dst.issuer.1 raw ne first tick ew head
      (Stamp.precedes O dst.stamp dst.prior hz mark cell tick early) path dst.hit dst.shared

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.Traffic.read
