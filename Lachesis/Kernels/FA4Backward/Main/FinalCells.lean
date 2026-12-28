import Kernels.FA4Backward.Main.FinalTrace
import Kernels.FA4Backward.Main.Operands

/-! # A dK or dV word, from its paired product to the bulk source

Unlike the split output of dQ, the 256-row paired instruction writes
a full 128-column row to each rank. The consumer's exact register slot
can therefore be indexed by the same key row and feature as its final
four-byte reduction. -/

namespace Lachesis.Backward.Main.Final
open Front Setup Script

set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {front : List Act} {m n j r s : Nat} {x : Grad} {rs log : List Record}
  {acts : S.Thread → List Act} {done : S.Thread → List Record → Prop}
  {pos : Nat → Nat}

theorem from_product (h : Active D t) (hu : Active D u) (pair : block u+block t%2 = block t)
    {a : Mma} (e : PairedLayout a) (hm : a.m = 256)
    (hd : a.d = (if x = .v then 128 else 384))
    (hx : x ≠ .q) (hs : s < 2) (hj : j < 8) (hr : r < 4) :
    let i := 4*(tid t%128)+512*j+r
    let y := Strips.keyCell x (Load.batch D t) (Load.pack D t) (pairX D t)
      (block t%2) (group t) s i
    (Reduce.cells t (column t x s) 32)[j*4+r]? =
      (outFp u (block t%2) a)[128*(y.i%128)+y.e]? := by
  intro i y
  obtain ⟨_,row,col,_⟩ := position h hx hs hj hr
  have small : y.e < 128 := by dsimp only [y,Strips.keyCell,group]; omega
  change y.i%128 = _ at row
  change _ = _ + y.e at col
  rw [e.out_get u _ (by omega : y.i%128 < a.m/2) small,e.wide hm,hd,hu.launch,pair,
    Reduce.cells,List.getElem?_map,List.getElem?_range (by omega : j*4+r < 32),Option.map_some]
  dsimp only
  rw [row,col]

/-- The unit and own events are in the execution graph. In particular,
the stored bits use the value read by the unit, with the pick from
that instruction for a nonnumerical reply. -/
theorem Trace.tensor (c : Trace D t m rs) (h : Active D t)
    (index : (schedule acts done t).Positions t n (H.runs t) (front ++ program D t)
      (log ++ rs ++ [exitRecord]) pos)
    (all : S.prog.Executes H.runs H.X) (hx : x ≠ .q) (hs : s < 2) (hj : j < 8) (hr : r < 4) :
    let i := 4*(tid t%128)+512*j+r
    let y := Strips.keyCell x (Load.batch D t) (Load.pack D t) (pairX D t)
      (block t%2) (group t) s i
    ∃ b e f g v w, b = front.length + atBurst D t x s ∧
      H.X.ev e = .own t (t,pos b) 0 (.issue .tcLd) ∧
      H.X.ev f = .unit e ⟨[(some 1,.cell (block t) (y.i%128)
        ((if x = .v then 128 else 384)+y.e))],.read .weak (.feed .tmem) v⟩ ∧
      H.X.ev g = .own t (t,pos (b+(j+2))) 0 (.acc
        ⟨sharedBytes (block t) (src t x+4*i) 4,.write .weak (v.loaded 4 w % 2^32)⟩) := by
  intro i y
  obtain ⟨k,pc,b,u,v,ordinal,load,store,_⟩ := c.records hx hs index
  have own : ownAt H.runs t (pos b) 0 0 = some (.issue .tcLd) := by rw [ownAt,load]; rfl
  have part := read_word t u pc (column t x s) k (j:=j*4+r) (by omega)
  have spill : ownAt H.runs t (pos (b+(j+2))) 0 r =
      some (.acc ⟨sharedBytes (block t) (src t x+4*i) 4,
        .write .weak (Reduce.word u v (j*4+r) % 2^32)⟩) := by
    rw [ownAt,store j hj]
    exact spill_word t x u v j hr
  obtain ⟨g,hg⟩ := all.own_event spill
  obtain ⟨f,e,⟨fp,op⟩,ev,iss,_,eq⟩ := all.unit_event load part own
  cases op <;> simp [Op.mapR] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  obtain ⟨_,row,col,_⟩ := position h hx hs hj hr
  change y.i%128 = _ at row
  change _ = _ + y.e at col
  refine ⟨b,e,f,g,u.unit 0 (j*4+r),v.num (j*4+r),ordinal,iss,?_,hg⟩
  rw [row,← col]
  exact ev

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.from_product
#print axioms Lachesis.Backward.Main.Final.Trace.tensor
