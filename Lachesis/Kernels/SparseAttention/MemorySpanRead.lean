import Kernels.SparseAttention.MemorySpanUse
import Kernels.SparseAttention.SharedPTag

/-! # Locating the score and accumulator transactions of a softmax lane -/

namespace Lachesis.SparseAttention.Memory
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j l m n u v r p I z : Nat} {e y : H.E} {V : Val}
    {data : Op H.E .unit} {st : Bool}

theorem score_lane (clock : Bank.Clock H) (hw : wp t < 4)
    (vis : Visit k t.1 0 0 (tasks k H.runs t.1) r p I) (hj : j < tiles k r)
    (head : H.X.ev y = .own t (t,i) 0 (.issue .tcLd))
    (he : H.X.ev e = .unit y ⟨[.cell t.1 t.2 z],.read .weak (.feed .tmem) V⟩)
    (box : 400 ≤ z ∧ z < 464)
    (start : H.AtTick t m (.wait (229576+8*((I+j)%3)) ((I+j)/3+1)))
    (stop : H.AtTick t n (.arrive 229544 (I+j) t.2))
    (lo : m < i) (hi : i < n) : ScoreCell H t.1 t.2 z e (38*(I+j)+36) := by
  have site : Here H t.1 t.2 z e :=
    ⟨.inl (by rw [Exec.Reads,Exec.acc?,he];rfl),
      by simp [Exec.In,Exec.fp,he],by simp [Exec.IsInit,he]⟩
  obtain ⟨_,a⟩ := ScoreCell.cover clock box site (by rw [Exec.issueOf,he];nofun)
  cases a with
  | step _ _ _ _ h => cases (h.body.place head he).2.2.1
  | fetch hw' hj' h =>
    obtain ⟨rfl,rfl,_⟩ := h.body.place head he
    have bounds := (Stamp.fetch hw' h.visit hj').bracket clock h.prior (on_route vis)
      (.mask hw hj) (by simp only [Bank.Cell,MbOp.offset];omega)
      (.scored hw hj) (by simp only [Bank.Cell,MbOp.offset];omega)
      start stop lo hi
    convert ScoreCell.fetch hw' hj' h using 1
    dsimp [time] at bounds
    omega

theorem product_lane (clock : Bank.Clock H) (hw : wp t < 4)
    (vis : Visit k t.1 0 0 (tasks k H.runs t.1) r p I) (hj : j < tiles k r) (nz : 0 < j)
    (head : H.X.ev y = .own t (t,i) 0 (.issue (io st)))
    (he : H.X.ev e = .unit y ⟨[.cell t.1 t.2 z],data⟩) (box : z < 256)
    (start : H.AtTick t m (pvMark (I+j-1)))
    (stop : H.AtTick t n (.arrive 229552 (I+j) t.2))
    (lo : m < i) (hi : i < n) : ProductCell H t.1 t.2 z e (10*(I+j-1)+8+st.toNat) := by
  have mem : (⟨.unit,data⟩ : Sigma (Op H.E)) ∈ H.X.acc? e := by rw [Exec.acc?,he];rfl
  have site : Here H t.1 t.2 z e :=
    ⟨(Exec.acc_mem mem).2,by simp [Exec.In,Exec.fp,he],(Exec.acc_mem mem).1⟩
  obtain ⟨_,a⟩ := ProductCell.cover clock box site (by rw [Exec.issueOf,he];nofun)
  cases a with
  | step _ _ _ _ _ h =>
    have bad := (h.body.place head he).2.2.1
    cases st <;> cases bad
  | @lane _ _ _ _ _ _ _ st' hw' row hj' role h =>
    obtain ⟨rfl,rfl,op,_⟩ := h.body.place head he
    obtain rfl : st = st' := by cases st <;> cases st' <;> first | rfl | cases op
    rw [show I+j-1=I+(j-1) by omega] at start
    have bounds := (role.atTime hw' h.visit hj').bracket clock h.prior (on_route vis)
      (.received hw (show j-1 < tiles k r by omega)) (by simp only [Bank.Cell,MbOp.offset];omega)
      (.pFull hw hj) (by simp only [Bank.Cell,MbOp.offset];omega)
      start stop lo hi
    convert ProductCell.lane hw' row hj' role h using 1
    simp only [Job.receive,time] at bounds
    split_ifs at bounds <;> omega

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.product_lane
