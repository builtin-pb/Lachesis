import Kernels.FA4SplitContext.CorrColumns
import Kernels.FA4SplitContext.StreamSource

/-! # Inverting a unit from the graph to its issuing row -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile Exec
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {env : Env Reg Location}
  {i j n col m pc addr scale : Nat} {r : Record}
  {e z : H.E} {x : Ev Location} {b : Access Location H.E .unit}
  {v : Nat → Nat} {post : List (List (Ev Location))}
  {us : List (Access Location Nat .unit)} {op : AsyncOp}

private theorem issued
    (hr : (H.runs t)[i]? = some ⟨[.issue op]::post,[us]⟩)
    (ev : H.X.ev z=.own t (t,i) 0 x) : x=.issue op := by
  obtain ⟨_,k,h,raw⟩ := H.own ev
  cases h
  cases k
  · exact (Option.some.inj ((show ownAt H.runs t i 0 0 = some (.issue op) by rw [ownAt,hr]; rfl).symm.trans raw)).symm
  simp [ownAt,hr] at raw

theorem read_origin (U : H.Units)
    (hr : (H.runs t)[i]? = some r) (ev : H.X.ev z=.own t (t,i) 0 x)
    (unit : H.X.ev e=.unit z b)
    (shape : (tcRead env pc addr (rowCells t.2.1.val t.2.2.val col n) v).shape m r) :
    x=.issue .tcLd ∧ ∃ d<n, ∃ y,
      b=⟨[(some 1,Loc.cell t.2.1.val (t.2.2.val%128) (col+d))],.read .weak (.feed .tmem) y⟩ := by
  obtain ⟨post,us,rfl,len,cells⟩ := read_cell_shape shape
  obtain rfl := issued hr ev
  obtain ⟨ix,step,all⟩ := U hr ev
  obtain ⟨d,hd,rfl⟩ := all e b unit
  have lt : d<n := by simpa [len,rowCells] using hd
  obtain ⟨y,hy⟩ := cells d (some 1,Loc.cell t.2.1.val (t.2.2.val%128) (col+d))
    (by simp [rowCells,lt])
  exact ⟨issued hr ev,d,lt,y,(Event.unit.inj (unit.symm.trans (step _ _ hy))).2⟩

theorem write_origin (U : H.Units)
    (hr : (H.runs t)[i]? = some r) (ev : H.X.ev z=.own t (t,i) 0 x)
    (unit : H.X.ev e=.unit z b)
    (shape : (rescaled env pc addr (rowCells t.2.1.val t.2.2.val col 16) v scale).shape m r) :
    x=.issue .tcSt ∧ ∃ d<16,
      b=⟨[(some 1,Loc.cell t.2.1.val (t.2.2.val%128) (col+d))],.write .weak (writeCell r d)⟩ := by
  obtain ⟨zs,h,sh⟩ := shape
  obtain ⟨post,us,rfl,len,cells⟩ := write_cell_shape sh (by rw [unpack_length h];simp [rowCells])
  obtain rfl := issued hr ev
  obtain ⟨ix,step,all⟩ := U hr ev
  obtain ⟨d,hd,rfl⟩ := all e b unit
  have lt : d<16 := by simpa [len,rowCells] using hd
  obtain ⟨y,_,hy⟩ := cells d (some 1,Loc.cell t.2.1.val (t.2.2.val%128) (col+d))
    (by simp [rowCells,lt])
  have data : writeCell ⟨[.issue .tcSt]::post,[us]⟩ d=y := writeCell_eq (by simp [hy])
  refine ⟨issued hr ev,d,lt,?_⟩
  rw [data]
  exact (Event.unit.inj (unit.symm.trans (step _ _ hy))).2

end Lachesis.FA4SplitContext.Corr.Fix
#print axioms Lachesis.FA4SplitContext.Corr.Fix.write_origin
