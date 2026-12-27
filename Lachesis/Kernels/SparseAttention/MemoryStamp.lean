import Kernels.SparseAttention.MemoryTime
import Kernels.SparseAttention.MemoryCommit
import Kernels.SparseAttention.MemoryPipe

/-! # The immediately preceding point on a lane's itinerary

A transfer between two marks is later than every wait through
the first mark, even if the wait and transfer belong to different
rows. The after-fence comes after every such wait. -/

namespace Lachesis.SparseAttention.Memory
open Front Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {m n i j p o : Nat} {z y : Job} {s r : Cursor} {a b : MbOp}
    {u : H.E} {op : AsyncOp}

def Stamp (H : History k d) (t : Thread k) (s : Cursor) (n : Nat) :=
  ∃ z ∈ work k H.runs t.1, ∃ a, s.mark = some a ∧ Bank.Cell a.offset ∧
    Pulse t z ⟨n,.tick a⟩

theorem Stamp.before (clock : Bank.Clock H) (f : Stamp H t s m) (g : Stamp H t r n)
    (hi : Prior H t i s) (hj : Prior H t j r) (lt : m < n) : i < j := by
  obtain ⟨_,hz,_,hm,cell,first⟩ := f
  obtain ⟨_,hy,_,hn,cell',last⟩ := g
  exact hi.before clock hm cell hz first hj hn cell' hy last lt

theorem Stamp.until (clock : Bank.Clock H) (f : Stamp H t s m) (hi : Prior H t i s)
    (at_ : H.AtTick t j b) (cell : Bank.Cell b.offset)
    (hy : y ∈ work k H.runs t.1) (last : Pulse t y ⟨n,.tick b⟩) (lt : m < n) : i ≤ j := by
  obtain ⟨_,hz,_,hm,c,first⟩ := f
  exact hi.until clock hm c hz first at_ cell hy last lt

theorem simultaneous (hz : z ∈ work k H.runs t.1) (hy : y ∈ work k H.runs t.1)
    (x : Pulse t z ⟨m,.tick a⟩) (y' : Pulse t y ⟨m,.tick b⟩) : a = b := by
  obtain ⟨i,li,ei⟩ := List.mem_iff_getElem.mp (x.mem (H := H) hz)
  obtain ⟨j,lj,ej⟩ := List.mem_iff_getElem.mp (y'.mem (H := H) hy)
  have ord := List.pairwise_iff_getElem.mp (ordered H t)
  rcases lt_trichotomy i j with l|rfl|l
  · have := ord _ _ li lj l
    simp [ei,ej] at this
  · cases ei.symm.trans ej
    rfl
  · have := ord _ _ lj li l
    simp [ei,ej] at this

theorem Stamp.acquire (clock : Bank.Clock H) (f : Stamp H t s n)
    (ent : Entered H t i s) (seen : s.seen = true)
    (head : H.X.ev u = .own t (t,i) 0 (.issue op)) (tc : op.tcgen05 = true)
    (cell : Bank.Cell o) (hy : y ∈ work k H.runs t.1)
    (wait : Pulse t y (Progress.wait m o p)) (le : m ≤ n) :
    ∃ j w v, H.AtTick t j (.wait o p) ∧ H.X.ev w = .own t (t,j) 1 (CLC.waited t.1 o p v) ∧
      H.X.BasePath w u := by
  obtain ⟨_,hz,a,hm,c,last⟩ := f
  obtain ⟨l,e,b,mark,ll,lb,after⟩ := ent.event hm seen head
  have previous : ∃ j < b, H.AtTick t j (.wait o p) := by
    rcases le.eq_or_lt with rfl|lt
    · cases simultaneous (H := H) hz hy last wait
      exact ⟨l,ll,mark⟩
    · obtain ⟨j,hj,h⟩ := clock.behind mark (clock.at_rank mark c hz last) hy wait cell lt
      exact ⟨j,hj.trans ll,h⟩
  obtain ⟨j,jb,tick⟩ := previous
  obtain ⟨w,v,he⟩ := wait_of clock tick after jb
  exact ⟨j,w,v,tick,he,path_after after (H.po he after (.inl jb)) (H.po after head (.inl lb))
    (by rw [tcgen05,head];exact tc) (allocator_read he)⟩

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Stamp.acquire
