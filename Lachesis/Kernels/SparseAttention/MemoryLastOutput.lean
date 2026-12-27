import Kernels.SparseAttention.MemorySpanLast
import Kernels.SparseAttention.MemoryLastScale

/-! # Final accumulator loads, including a partially skipped output epilogue -/

namespace Lachesis.SparseAttention.Memory
open Front Progress Lachesis.SparseAttention.Mma

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c : Fin k.nctas}
    {a z b h r p I : Nat}
    (O : Order H) (life : Lifetime H) (vis : Visit k c 0 0 (tasks k H.runs c) r p I)
    (W : VisitWitness H c r p I)
    {F : Soft.Family k H.runs c r I} (st : F.Stamped H.AtTick)

include vis O life st

theorem last_output (hb : b < 2) (hh : h < 64) (ha : a < 4) (hz : z < 64) :
    let y := F.lane b h
    ToLoad H.X (LastCell H.X) (W.events.result (tiles k r-1) (64*Output.strip b a+z)) (F.thread b h)
      (y.output.pos (3+a*Output.period (F.thread b h) y.last.live)) (64*a+z) := by
  intro y rd u v head read
  have good := F.valid _ hb _ hh
  have box : 64*a+z < 256 := by omega
  have dst := final_lane O.clock good.output (st _ hb _ hh).output good.outSites head read box
    (good.output.mono (by omega)) (good.output.mono (by
      change 3+a*Output.period (F.thread b h) y.last.live < 4+4*Output.period (F.thread b h) y.last.live
      have := Nat.mul_le_mul_right (Output.period (F.thread b h) y.last.live) ha.le
      omega))
  have inside : (F.thread b h).2.val < 128 := by rw [F.index _ hb _ hh];omega
  have := two_le_tiles k r
  have bound := Output.strip_lt hb ha
  have src := value_result O vis W (show tiles k r - 1 < tiles k r by omega)
    (show 64*Output.strip b a+z < 512 by omega) inside
  have col : cellCol (64*Output.strip b a+z) = 64*a+z := by unfold cellCol Output.strip;omega
  rw [col] at src
  rw [F.block _ hb _ hh] at dst ⊢
  let R := ProductCell.ranked (c := c) (h := (F.thread b h).2.val) O life box
  exact R.last (i := 10*(I+(tiles k r-1))+7) (j := 10*(I+tiles k r-1)+8) src dst
    (by rw [Exec.Writes,read,Exec.acc?,read];nofun) (by intros _ _ _ _ _ _;omega)

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.last_output
