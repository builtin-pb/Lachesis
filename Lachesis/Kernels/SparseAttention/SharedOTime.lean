import Kernels.SparseAttention.SharedOStation
import Kernels.SparseAttention.MemoryStamp

/-! # A row's staging accesses lie before the next row's drain arrival -/

namespace Lachesis.SparseAttention.Memory.Panel
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {s t : Thread k}
    {i j n m w p I B B' a v c z q h : Nat} {e f x y : H.E} {u : Val}
    {R : Rec} {S T : Cursor} {tick : Option MbOp}

open Progress

theorem Station.stamp (site : Station H c t i B p)
    (mark : S.mark = some (pvMark B)) : Stamp H t S (time (B+1)+18) := by
  obtain ⟨w,I,vis,eq⟩ := site.visit
  refine ⟨_,on_route vis,_,mark,lastCell B,?_⟩
  have shape : B = I+(tiles k w-1) := by unfold tiles at *; omega
  have lt : tiles k w-1 < tiles k w := by unfold tiles; omega
  have ev := Pulse.received (t := t) (z := ⟨w,p,I⟩) site.soft lt
  have add : tiles k w-1+1 = tiles k w := by unfold tiles; omega
  simpa only [Job.receive,add,↓reduceIte,← shape,Progress.wait,pvMark] using ev

private theorem drainRow {j p : Nat} (clock : Bank.Clock H)
    (tag : H.AtTick t j (.arrive 229560 p t.2)) :
    ∃ w I, Visit k t.1 0 0 (tasks k H.runs t.1) w p I := by
  obtain ⟨n,rank⟩ := clock.ranked tag (by unfold Bank.Cell; omega : Bank.Cell 229560)
  obtain ⟨z,hz,pulse⟩ := rank.when_
  have vis := Progress.visit (q := 0) (L := 0) (H.setup.tasks_jobs H.issued.2.2 _) hz
  generalize eq : Point.mk n (.tick (.arrive 229560 p t.2)) = point at pulse
  have phase : p = z.p := by
    cases pulse <;> simp [Progress.wait,Progress.give] at eq <;> omega
  exact ⟨_,_,phase.symm ▸ vis⟩

theorem Station.until (clock : Bank.Clock H) (site : Station H c t i B p)
    (tag : H.AtTick t j (.arrive 229560 (p+1) t.2)) : i ≤ j := by
  obtain ⟨r,J,v⟩ := drainRow clock tag
  obtain ⟨w,I,vis,eq⟩ := site.visit
  have := vis.compare v
  obtain ⟨_,pr,mark⟩ := site.fromPV
  exact (site.stamp mark).until clock pr tag (by unfold Bank.Cell; omega : Bank.Cell 229560)
    (on_route v) (.drain site.soft) (by simp only [time]; omega)

theorem Station.before (clock : Bank.Clock H) (left : Station H c t i B p)
    (right : Station H c t j B' q) (lt : B < B') : i < j := by
  obtain ⟨_,pr,mark⟩ := left.fromPV
  obtain ⟨_,pr',mark'⟩ := right.fromPV
  exact (left.stamp mark).before clock (right.stamp mark') pr pr' (by unfold time; omega)

end Lachesis.SparseAttention.Memory.Panel
#print axioms Lachesis.SparseAttention.Memory.Panel.Station.until
