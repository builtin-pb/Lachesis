import Kernels.FA4SplitContext.CombineScheduled
import Kernels.FA4SplitContext.CombineFilled

/-! # A reused ring position is ordered by the previous iteration's wait -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k s n b h : Nat} {z : State}
  {R : Replies} {r : Record} {P : Path H t (trace t c p a b R) z 790}
  {v v' : Val} {d w e y : H.E} {src : List Location}

theorem Filled.proxy (D : Filled H t i src (stage t k) v e y d) :
    H.X.proxy d = .generic := by
  simp [Exec.proxy,D.write,D.async,Op.operand?,AsyncOp.asyncProxy,AsyncOp.bulk,
    AsyncOp.tcgen05,AsyncOp.committed]

theorem Filled.ordered_before (D : Filled H t (P.along.pos (close R t c p a b k-1))
    src (stage t k) v e y d)
    (U : H.Units) (small : R.trips (c.count b) ≤ 9)
    (hk : k < R.trips (c.count b)) (early : s+4 ≤ k)
    (sent : close R t c p a b k-1 < P.done.length)
    (hr : (H.runs t)[i]? = some (copiedBytes ((blocks R c p t b).src s) (stage t s) v'))
    {x} (W : Shared.Writer H w x n t i (copiedBytes ((blocks R c p t b).src s) (stage t s) v'))
    (wr : H.X.Writes w) (at_ : Point P i j)
    (eq : j+1 = close R t c p a b s) (ne : w ≠ d) : H.X.Cause w d := by
  have gap := close_gap (t:=t) (p:=p) (a:=a) hk (show s < k-3 by omega)
  have where_ : Point P (P.along.pos (close R t c p a b k-1)) (close R t c p a b k-1) :=
    .inl ⟨sent,rfl⟩
  have hold := where_.through gap.le
  have old := close_strict R t c p a b (by omega : s < s+3)
  have lt := (at_.order where_).mpr (by omega)
  obtain ⟨e',y',w',D'⟩ := filled U hr (H.visible_before D.issue lt hr)
  obtain rfl := D'.unique hr W wr
  have pos : i = P.along.pos (close R t c p a b s-1) := by
    rcases at_ with ⟨_,rfl⟩|⟨hj,_⟩
    · rw [←eq,Nat.add_sub_cancel]
    omega
  subst i
  obtain ⟨h,before,wait,atWait,commits⟩ :=
    hold.four D.issue (scheduled small (show s < R.trips (c.count b) by omega)) D'.issue
  have po := CausalPo.ordinary (H.po atWait D.issue (.inl before))
    (by simp [tcgen05,atWait]) (by simp [tcgen05,D.issue,AsyncOp.tcgen05,AsyncOp.committed])
  have edge : H.X.IssueEdge e d :=
    ⟨by simp [obj,acc?,D.write,Op.obj],by simp [issueOf,D.write]⟩
  exact fill_before D'.write D'.async atWait commits (po.base.trans edge.base)
    ne D.proxy (by rw [Exec.address,D'.write,Exec.address,D.write]; rfl)

end Lachesis.FA4SplitContext.Combine
