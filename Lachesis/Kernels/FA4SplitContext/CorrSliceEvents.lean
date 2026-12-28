import Kernels.FA4SplitContext.CorrTransfer
import Kernels.FA4SplitContext.CorrRescale

/-! # The values on the executed read and write units

These lemmas locate the named unit, down to the addressed column. They
do not assume a value for the prior accumulator or select a read source. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
open Dispatch (Record Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t : S.Thread}
  {j k g u d col n pc addr scale : Nat} {v : Nat → Nat}
  {es : List (Entry Location)}

theorem column_read (Q : Along 0 es (H.runs t)) (pt : H.Present t) (U : H.Units)
    (atX : es[k]? = some (tcRead (S.prog.env t) pc addr (rowCells t.2.1.val t.2.2.val col n) v))
    (hd : d<n) :
    ∃ i r, H.X.ev i = .own t (t,Q.pos k) 0 (.issue .tcLd) ∧
      H.X.ev r = .unit i ⟨[(some 1,Loc.cell t.2.1.val (t.2.2.val%128) (col+d))],
        .read .weak (.feed .tmem) (.num (v d))⟩ := by
  obtain ⟨s,hs,shape,reply⟩ := Q.visit atX
  obtain ⟨post,us,rfl,_,cells⟩ := read_cell_shape shape
  obtain ⟨i,issue⟩ := pt (k:=0) (j:=0) (i:=Q.pos k) (by rw [ownAt,hs]; rfl)
  obtain ⟨ix,step,_⟩ := U hs issue
  obtain ⟨z,hz⟩ := cells d (some 1,Loc.cell t.2.1.val (t.2.2.val%128) (col+d))
    (by simp [rowCells,hd])
  have read := reply.2 us (by simp) d (by simpa [rowCells])
  rw [hz] at read
  have eq : z = .num (v d) := by simpa using read
  rw [eq] at hz
  exact ⟨i,ix d,issue,step _ _ hz⟩

theorem unpack_length {ks zs : List Nat} (h : List.Forall₂ (product v scale) ks zs) :
    (zs.flatMap unpack).length = 2*ks.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    simp [unpack]
    <;> omega

theorem column_write (Q : Along 0 es (H.runs t)) (pt : H.Present t) (U : H.Units)
    (active : ∀ x ∈ es, x.Active)
    (atX : es[k]? = some (rescaled (S.prog.env t) pc addr
      (rowCells t.2.1.val t.2.2.val col 16) v scale))
    (hd : d<16) :
    ∃ i w, H.X.ev i = .own t (t,Q.pos k) 0 (.issue .tcSt) ∧
      H.X.ev w = .unit i ⟨[(some 1,Loc.cell t.2.1.val (t.2.2.val%128) (col+d))],
        .write .weak (writeCell (recordAt (H.runs t) k) d)⟩ := by
  obtain ⟨s,hs,⟨zs,prods,shape⟩,_⟩ := Q.visit atX
  have name := Q.record active atX hs
  have len : (zs.flatMap unpack).length = (rowCells t.2.1.val t.2.2.val col 16).length := by
    rw [unpack_length prods]
    simp [rowCells]
  obtain ⟨post,us,rfl,_,_⟩ := write_cell_shape shape len
  obtain ⟨i,issue⟩ := pt (k:=0) (j:=0) (i:=Q.pos k) (by rw [ownAt,hs]; rfl)
  rw [name]
  obtain ⟨w,ev,_⟩ := write_cell_event U hs shape len issue (j:=d)
    (l:=(some 1,Loc.cell t.2.1.val (t.2.2.val%128) (col+d))) (by simp [rowCells,hd])
  exact ⟨i,w,issue,ev⟩

end Lachesis.FA4SplitContext.Corr.Fix
#print axioms Lachesis.FA4SplitContext.Corr.Fix.column_write
