import Kernels.SparseAttention.MemoryNoScale
import Kernels.SparseAttention.MemoryLastScale

/-! # Consecutive tiles with an unchanged denominator scale -/

namespace Lachesis.SparseAttention.Memory
open Front Progress Lachesis.SparseAttention.Mma

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c : Fin k.nctas}
    {j e b h r p I : Nat}
    (O : Order H) (life : Lifetime H) (vis : Visit k c 0 0 (tasks k H.runs c) r p I)
    (W : VisitWitness H c r p I)
    {F : Soft.Family k H.runs c r I} (st : F.Stamped H.AtTick)

include vis O life st

theorem last_keep (hj : j < tiles k r) (nz : 0 < j) (hb : b < 2) (hh : h < 64)
    (no : ((F.lane b h).stage j).tile.moves = false) (he : e < 512) :
    LastCell H.X (W.events.result (j-1) e) (W.events.start j e)
      (.cell c (h+64*b) (cellCol e)) := by
  have hw : wp (F.thread b h) < 4 := by rw [F.warp hb hh];omega
  have hv := vis
  rw [← F.block _ hb _ hh] at hv
  have box : cellCol e < 256 := by unfold cellCol;omega
  have inside : h+64*b < 128 := by omega
  let R := ProductCell.ranked (c := c) (h := h+64*b) O life box
  have src := value_result O vis W (e := e) (show j-1 < tiles k r by omega) he inside
  have dst := value_start O vis W hj nz he inside
  have read := (W.events.pv j hj (e/256) (by omega) 0 (by decide)).c (by simp [Layout.pv,Nat.ne_of_gt nz])
  refine R.last (i := 10*(I+(j-1))+7) (j := 10*(I+j)) src dst
    (by rw [Events.start,Exec.Writes,read,Exec.acc?,read];nofun) ?_
  intro x n middle wr lo hi
  change ProductCell H c (h+64*b) (cellCol e) x n at middle
  cases middle with
  | step _ _ _ _ _ a =>
    have eq := a.body.writes.mp wr
    rw [eq,Bool.toNat_true] at lo hi
    omega
  | @lane t _ _ _ _ _ _ flag hw' row hj' role a =>
    obtain rfl := a.body.writes.mp wr
    rw [Bool.toNat_true] at lo hi
    have same : t = F.thread b h := Prod.ext ((Fin.ext a.cta).symm.trans (F.block _ hb _ hh).symm)
      (Fin.ext (by rw [F.index _ hb _ hh];omega))
    subst t
    have step := (F.valid _ hb _ hh).steps _ hj
    have handoff := step.handoff
    rw [no] at handoff
    rw [a.cta, ← row] at a
    exact no_scale O.clock hw hv hj nz step.send ((st _ hb _ hh).steps _ hj).2
      handoff hj' role a (by omega)

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.last_keep
