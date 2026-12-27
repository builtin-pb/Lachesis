import Kernels.SparseAttention.SharedPCover
import Kernels.SparseAttention.MmaProfileVisit
import Kernels.SparseAttention.MmaProfileCommit

/-! # Recovering the tile number from the two bracketing phases -/

namespace Lachesis.SparseAttention.Memory
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j l b n a w p I c z : Nat} {x : H.E}

theorem Stamp.bracket {s : Cursor} {job : Job} {first last : MbOp} {m q : Nat}
    (stamp : Stamp H t s n) (clock : Bank.Clock H) (prior : Prior H t i s)
    (route : job ∈ work k H.runs t.1)
    (start : Pulse t job ⟨m,.tick first⟩) (startCell : Bank.Cell first.offset)
    (stop : Pulse t job ⟨q,.tick last⟩) (stopCell : Bank.Cell last.offset)
    (before : H.AtTick t l first) (after : H.AtTick t b last) (lo : l < i) (hi : i < b) :
    m ≤ n ∧ n ≤ q := by
  constructor
  · by_contra! h
    exact lo.not_ge (stamp.until clock prior before startCell route start h)
  · by_contra! h
    obtain ⟨_,hz,_,mark,cell,pulse⟩ := stamp
    obtain ⟨g,lt,tag⟩ := prior.behind clock mark cell hz pulse stopCell route stop h
    exact (lt.trans hi).ne (clock.at_unique tag after stopCell)

namespace Publication

theorem sender (clock : Bank.Clock H) (hw : wp t < 4)
    (v : Visit k t.1 0 0 (tasks k H.runs t.1) w p I) (hj : j < tiles k w)
    {m q : Nat} (before : H.AtTick t m (masksDone t (I+j)))
    (after : H.AtTick t q (.arrive 229552 (I+j) t.2)) (lo : m < i) (hi : i < q)
    {fp : List Loc} (e : H.X.ev x = .own t (t,i) 0 (.acc ⟨fp,.write .weak n⟩))
    (hit : H.X.In x (sm c z)) (low : 221184 ≤ z) (high : z < 229376) :
    Use H c z x (2*(I+j)) := by
  have wr : H.X.Writes x := by rw [Exec.Writes,e,Exec.acc?,e];rfl
  obtain ⟨_,use⟩ := cover clock low high (.inr wr) hit (by simp [Exec.IsInit,e])
  cases use with
  | load r => exact (r.readOnly wr).elim
  | write s =>
    obtain ⟨_,_,ee⟩ := s.word.event
    cases ee.symm.trans e
    have bound := s.stamp.bracket clock s.prior (on_route v)
      (.masked hw hj) (by simp only [Bank.Cell,MbOp.offset];omega)
      (.pFull hw hj) (by simp only [Bank.Cell,MbOp.offset];omega)
      before after lo hi
    convert Use.write s using 1
    dsimp [whenWritten,time] at bound
    split at bound <;> omega

theorem receiver (clock : Bank.Clock H) (hw : Issuer t)
    (v : Visit k t.1 0 0 (tasks k H.runs t.1) w p I) (hj : j < tiles k w)
    {m q : Nat} (before : H.AtTick t m (.wait 229552 (I+j+1)))
    (after : H.AtTick t q (.arrive (229464+8*((I+j)%3)) ((I+j)/3) 0))
    (lo : m < i) (hi : i < q)
    {e : H.E} {fp : List Loc} {op : AsyncOp} {a : Val}
    (head : H.X.ev e = .own t (t,i) 0 (.issue op))
    (read : H.X.ev x = .unit e ⟨fp,.read .weak (.feed .src) a⟩)
    (hit : H.X.In x (sm c z)) (low : 221184 ≤ z) (high : z < 229376) :
    Use H c z x (2*(I+j)+1) := by
  have rd : H.X.Reads x := by rw [Exec.Reads,Exec.acc?,read];rfl
  obtain ⟨_,use⟩ := cover clock low high (.inl rd) hit (by simp [Exec.IsInit,read])
  cases use with
  | write r =>
    obtain ⟨_,_,ee⟩ := r.word.event
    cases ee.symm.trans read
  | load s =>
    obtain ⟨_,_,_,issue,ee,_⟩ := s.source.event
    cases ee.symm.trans read
    cases issue.symm.trans head
    have bound := s.stamp.bracket clock s.prior (on_route v)
      (.pReady hw hj) (by simp only [Bank.Cell,MbOp.offset];omega)
      (.pvDone hw hj) (by simp only [Bank.Cell,MbOp.offset];omega)
      before after lo hi
    convert Use.load s using 1
    dsimp [Job.pv,time] at bound
    split_ifs at bound <;> omega

end Publication
end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Publication.receiver
