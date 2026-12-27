import Kernels.SparseAttention.MemoryInputGather
import Kernels.SparseAttention.MemoryRelease

/-! # New query loads after a prior row

The preceding writes have all been acquired by the issuer. For
reads the final P rendezvous also reports the prior score product
and, through its update of the running output, the penultimate PV.
-/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
    {r p I i j g c z n m o b l h u : Nat} {e x w y q : H.E}
    {S : Cursor} {op : AsyncOp} {v : Val} {A B : Job} {rot : Bool}

theorem Query.before (clock : Bank.Clock H)
    (dst : Query H c z y t n r p I rot i)
    (cell : Bank.Cell o) (hz : A ∈ work k H.runs t.1)
    (seen : Pulse t A (Progress.wait l o h)) (early : l < time I+80) :
    ∃ q < n, H.AtTick t q (.wait o h) := by
  have hi := dst.strip
  have give : ∃ u ≥ time I+80, Pulse t (⟨r,p,I⟩ : Job)
      (Progress.give u (Box.qbar rot) p (1+i)) := by
    cases rot
    · exact ⟨time I+82+i,by omega,.qLoad dst.issuer hi⟩
    · change i < 2 at hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact ⟨_,le_rfl,.rope1 dst.issuer⟩
      · exact ⟨time I+81,by omega,.rope2 dst.issuer⟩
  obtain ⟨u,lo,last⟩ := give
  have rank := clock.at_rank dst.stamp
    (by simp only [Bank.Cell,MbOp.offset,Box.qbar];split <;> omega) (on_route dst.visit) last
  exact clock.behind dst.stamp rank hz seen cell (early.trans_le lo)

theorem Traffic.writeTime (a : Traffic H c z e b m)
    (wr : H.X.Writes e) (lt : b < 8*I) : m < time I+80 := by
  cases a with
  | query => unfold time;split <;> omega
  | rope => unfold time;omega
  | gather q => have := q.strip;unfold time;omega
  | sample q => exact (q.noWrite wr).elim

theorem Traffic.writeQuery (O : Order H) (he : (k.prog d).Executes H.runs H.X)
    (F : Fences H) (a : Traffic H c z e b m) (dst : Query H c z y t n r p I rot i)
    (wr : H.X.Writes e) (lt : b < 8*I) : H.X.Cause e y := by
  have ready := a.ready O he F wr
  obtain ⟨_,hz,_,_,cell,mark,gen,got⟩ := ready.sender t dst.issuer dst.cta
  obtain ⟨q,before,site⟩ := dst.before O.clock cell hz mark (a.writeTime wr lt)
  obtain ⟨_,head,path⟩ := fill_path dst.body
  obtain ⟨_,_,ew⟩ := wait_of O.clock site head before
  have first := got q _ _ site ew
  have ne := a.ne O.clock (.query dst) lt (.inl wr)
  rcases a.proxy with async|raw
  · exact async.same (sharedFill dst.body) a.hit dst.hit ne
      (first.path ((waited ew head (by rw [tcgen05,head];rfl) before).trans path))
  · obtain rfl := gen raw
    exact afterRight F dst.cta dst.issuer.1 raw ne first site ew head before path dst.hit
      (sharedFill dst.body)

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.Query.before
