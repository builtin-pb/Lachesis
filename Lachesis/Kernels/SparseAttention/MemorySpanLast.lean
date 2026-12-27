import Kernels.SparseAttention.MemorySpanOutput
import Kernels.SparseAttention.MemorySpanRead

/-! # The optional output load reads the last tile -/

namespace Lachesis.SparseAttention.Memory
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j m n b r p I z : Nat} {e y : H.E} {V : Val}
    {xs : List Tree.Item} {pos : Nat → Nat} {a a' : MbOp} {s : Cursor}

theorem Prior.previous (clock : Bank.Clock H) (prior : Prior H t i s)
    (mark : s.mark = some a) (ca : Bank.Cell a.offset)
    (start : H.AtTick t m a') (cb : Bank.Cell a'.offset) (lo : m < i)
    (none : ∀ j op, m < j → j < i → H.AtTick t j op → False) : a = a' := by
  obtain ⟨j,ji,hj,_,_,place⟩ := prior _ mark
  rcases lt_trichotomy j m with lt|rfl|gt
  · have := clock.before hj ca lt
    have := clock.before start cb lo
    have := place ca
    omega
  · exact clock.same hj start ca cb
  exact (none _ _ gt ji hj).elim

theorem final_lane (clock : Bank.Clock H)
    (placed : Tree.Positions (H.runs t) xs pos) (stamp : Tree.Stamped (H.AtTick t) xs pos)
    {live : Bool} {acc vs : Nat → Nat → Nat} (sites : Output.Sites t r I b m live xs acc vs)
    (head : H.X.ev y = .own t (t,i) 0 (.issue .tcLd))
    (he : H.X.ev e = .unit y ⟨[.cell t.1 t.2 z],.read .weak (.feed .tmem) V⟩)
    (box : z < 256) (lo : pos 0 < i) (hi : i < pos (4+4*Output.period t live)) :
    ProductCell H t.1 t.2 z e (10*I+8) := by
  have site : Here H t.1 t.2 z e :=
    ⟨.inl (by rw [Exec.Reads,Exec.acc?,he];rfl),
      by simp [Exec.In,Exec.fp,he],by simp [Exec.IsInit,he]⟩
  obtain ⟨_,a⟩ := ProductCell.cover clock box site (by rw [Exec.issueOf,he];nofun)
  cases a with
  | step _ _ _ _ _ h => cases (h.body.place head he).2.2.1
  | @lane _ _ _ _ _ _ _ st hw row hj role h =>
    obtain ⟨rfl,rfl,op,_⟩ := h.body.place head he
    obtain rfl : st = false := by cases st <;> first | rfl | cases op
    have eq := h.prior.previous clock role.mark
      (by simp only [Bank.Cell,MbOp.offset,pvMark];omega)
      (Mma.tagged stamp sites.wait rfl) (by simp only [Bank.Cell,MbOp.offset];omega) lo
      (fun _ _ l g ht => sites.noTick clock placed l (g.trans hi) ht)
    convert ProductCell.lane hw row hj role h using 1
    simp only [pvMark,MbOp.wait.injEq,Bool.toNat_false] at eq ⊢
    omega

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.final_lane
