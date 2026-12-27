import Kernels.SparseAttention.MaskPosition
import Kernels.SparseAttention.MaskCross

/-! # Crossing one mask phase with both endpoints still in a prefix -/
namespace Lachesis.SparseAttention.MaskRole
open Front Memory Progress Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
    {i j p n m o z b c : Nat} {A B : Access Loc Empty .thread} {y w : Job}
    {x e : H.E} {a : MbOp} {u v : Cursor}

theorem between {l seat : Nat} {fp gp : List Loc} {L R : Op Empty .thread}
    (O : Memory.Order H) (exe : (k.prog d).Executes H.runs H.X)
    (same : s.1 = t.1) (range : 229576 ≤ o ∧ o < 229624)
    (left : H.X.ev x = .own s (s,i) 0 (.acc ⟨fp,L⟩))
    (right : H.X.ev e = .own t (t,j) 0 (.acc ⟨gp,R⟩))
    (prior : Prior H s i u) (mark : u.mark = some a) (cell : Bank.Cell a.offset)
    (unticked : ∀ a, ¬H.AtTick s i a)
    (hy : y ∈ work k H.runs s.1) (first : Pulse s y ⟨n,.tick a⟩)
    (pay : Pulse s y (give m o p seat)) (early : n < m)
    (plain : H.X.tcgen05 x = false) (plain' : H.X.tcgen05 e = false)
    (px : H.X.proxy x = .generic) (pe : H.X.proxy e = .generic)
    (waiter : H.AtTick t l (.wait o (p+1))) (late : l < j) :
    H.X.Cause x e := by
  have co : Bank.Cell o := by unfold Bank.Cell; omega
  obtain ⟨_,_,ew⟩ := O.clock.acquired waiter (H.past_of right _ late)
  obtain ⟨q,_,_,send,_,_⟩ := O.paid same co hy pay waiter ew
  have before : i < q :=
    lt_of_le_of_ne (prior.until O.clock mark cell hy first send co hy pay early)
      (by rintro rfl; exact unticked _ send)
  exact cross exe (Bank.Synced.matrix O.sync) same range send waiter left right before late
    plain plain' px pe

end Lachesis.SparseAttention.MaskRole
