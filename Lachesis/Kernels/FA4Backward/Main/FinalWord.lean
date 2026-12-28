import Kernels.FA4Backward.Main.FinalCells
import Kernels.FA4Backward.Main.FinalSender

/-! # A reduction's source word at its elected lane

Use the shared offset recovered by `Final.owner`. Equality of this
offset identifies the warpgroup even if the spilling and issuing
threads belong to different warps. The global destination identifies
the exact tensor row and column in the spilling thread's trace. -/

namespace Lachesis.Backward.Main.Final
open Front Setup Script

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {front : List Act} {m n j r s i : Nat} {y : Cell} {rs log : List Record}
  {acts : S.Thread → List Act} {done : S.Thread → List Record → Prop}
  {pos : Nat → Nat}

theorem Trace.spill (c : Trace D u m rs) (hu : Active D u)
    (index : (schedule acts done u).Positions u n (H.runs u) (front ++ program D u)
      (log ++ rs ++ [exitRecord]) pos)
    (ex : S.prog.Executes H.runs H.X)
    (hy : y.Valid {D.c with keys := D.c.padded .k}) (hx : y.x ≠ .q)
    (hs : s < 2) (hi : i < 4096) (addr : accumulator D.c y = dest D t y.x s + 4*i)
    (hb : block u = block t) (hj : j < 8) (hr : r < 4)
    (slot : offset u y.x j + 4*r = src t y.x + 4*i) :
    ∃ b e f g v w, b = front.length + atBurst D u y.x s ∧
      H.X.ev e = .own u (u,pos b) 0 (.issue .tcLd) ∧
      H.X.ev f = .unit e ⟨[(some 1,.cell (block t) (y.i%128)
        ((if y.x = .v then 128 else 384)+y.e))],.read .weak (.feed .tmem) v⟩ ∧
      H.X.ev g = .own u (u,pos (b+(j+2))) 0 (.acc
        ⟨sharedBytes (block t) (src t y.x+4*i) 4,.write .weak (v.loaded 4 w % 2^32)⟩) := by
  have word : 4*(tid u%128)+512*j+r < 4096 := by omega
  have grp : group u = group t ∧ 4*(tid u%128)+512*j+r = i := by
    rw [offset_eq] at slot
    unfold src at slot
    omega
  have dst : dest D u y.x s = dest D t y.x s := by
    simp only [dest_eq,Load.pack,Load.batch,pairX,hb,grp.1]
  obtain ⟨valid,_,_,whereAt⟩ := target hu hx hs word
  have same := Layout.accumulator_unique D.inv.sizes hy valid rfl (by
    rw [addr,whereAt,dst,grp.2]
    unfold Front.Apart
    omega)
  obtain ⟨b,e,f,g,v,w,ordinal,own,read,store⟩ := c.tensor hu index ex hx hs hj hr
  rw [← same,hb] at read
  rw [← offset_eq,slot,hb] at store
  exact ⟨b,e,f,g,v,w,ordinal,own,read,store⟩

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.Trace.spill
