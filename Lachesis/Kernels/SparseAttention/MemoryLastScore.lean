import Kernels.SparseAttention.MemorySpanRank
import Kernels.SparseAttention.MemorySpanRead

/-! # Each per-lane score read immediately follows the last QK product -/

namespace Lachesis.SparseAttention.Memory
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c : Fin k.nctas}
    {j l b h r p I : Nat}
    (O : Order H) (life : Lifetime H) (vis : Visit k c 0 0 (tasks k H.runs c) r p I)
    (W : Mma.VisitWitness H c r p I)
    {F : Soft.Family k H.runs c r I} (st : F.Stamped H.AtTick)

include O life vis st

theorem last_fetch (hj : j < tiles k r) (hb : b < 2) (hh : h < 64) (hl : l < 64) :
    Mma.ToLoad H.X (Mma.LastCell H.X) ((W.events.scores j 17).write true) (F.thread b h)
      (((F.lane b h).stage j).body.pos (4+l/32)) (400+l) := by
  intro rd y v head read
  have step := (F.valid _ hb _ hh).steps _ hj
  have stamps := ((st _ hb _ hh).steps _ hj).1
  have lo := Mma.tagged stamps step.sites.beginScores.mask rfl
  have hi := Mma.tagged stamps step.sites.doneScores rfl
  have wp' := F.warp hb hh
  have hv := vis
  rw [← F.block _ hb _ hh] at hv
  have box : 400 ≤ 400+l ∧ 400+l < 464 := by omega
  have dst := score_lane (t := F.thread b h) O.clock (by omega) hv hj head read box lo hi
    (step.body.mono (by omega)) (step.body.mono (by omega))
  have hi' : (F.thread b h).2.val < 128 := by rw [F.index _ hb _ hh];omega
  have src := score_write O.clock vis W hj (show 17 < 18 by decide) hi' box
  let R := ScoreCell.ranked (c := c) (h := (F.thread b h).2.val) O life box
  rw [F.block _ hb _ hh] at dst ⊢
  exact R.last (i := 2*(19*(I+j)+17)+1) (j := 38*(I+j)+36) src dst
    (by rw [Exec.Writes,read,Exec.acc?,read];nofun) (by intros _ _ _ _ _ _;omega)

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.last_fetch
