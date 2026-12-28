import Kernels.FA4SplitContext.CorrProductLane
import Kernels.FA4SplitContext.CorrVisible
import Kernels.FA4SplitContext.MatrixGroups

/-! # Every correction write has a unique visit
The row fixes the lane, the half and column fix the transfer in the
sweep, and the column's residue fixes the element of that transfer. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {s t : S.Thread}
  {i j k d u : Nat} {w r z : H.E} {L : Lane H B t}

private theorem tag {name : H.E → Name S.Thread Location}
    (hn : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name))
    (hu : u<2) (hd : d<128) (hj : j<turns c B.b B.s) (run : sweeping H B t u j)
    (pos : Combine.Point L.path i (sliceAt H B t j u (d/16)+1))
    (ev : H.X.ev z=.own t (t,i) 0 (.issue .tcSt))
    (unit : H.X.ev w=.unit z ⟨[cell t u d],.write .weak (written H B t j u d)⟩) :
    name w=.unit t i 0 (d%16) := by
  obtain ⟨_,m,eq,issue,_⟩ := Prog.own_name hn ev
  cases eq
  obtain ⟨_,_,_,k,rec,access,key,hr,hy,link,same⟩ := Prog.unit_name hn unit
  cases issue.symm.trans link
  obtain ⟨zs,prods,shape⟩ := pos.shape
    (slice_get H B t hj hu (g:=d/16) (by omega) run).2 hr
  obtain ⟨_,us,rfl,len,entries⟩ := write_cell_shape shape
    (by rw [unpack_length prods];simp [rowCells])
  cases m with
  | succ m => simp at hy
  | zero =>
    change us[k]?=some access at hy
    have hk := (List.getElem?_eq_some_iff.mp hy).1
    have small : k<16 := by simpa [len,rowCells] using hk
    obtain ⟨_,_,found⟩ := entries k
      (some 1,.cell t.2.1.val (t.2.2.val%128) (column u (d/16)+k))
      (by simp [rowCells,small])
    cases Option.some.inj (hy.symm.trans found)
    have eq := congrArg Access.fp same
    simp only [cell,List.cons.injEq,Prod.mk.injEq,Loc.cell.injEq,column] at eq
    rwa [show d%16=k by omega]

theorem Transfer.unique (A : Transfer L u d j true w) (Z : Transfer L u d j true r)
    (hu : u<2) (hd : d<128) : w=r := by
  cases A with
  | store hj run pt ev unit =>
    cases Z with
    | store hk run' pt' ev' unit' =>
      obtain ⟨_,inj,_,hn,_⟩ := H.graph
      obtain eq := pt.same_index pt'
      cases eq
      exact inj ((tag hn hu hd hj run pt ev unit).trans (tag hn hu hd hk run' pt' ev' unit').symm)

theorem Lane.classified (L : Lane H B t) (C : Certified H) (hu : u<2) (hd : d<128)
    (writer : Matrix.Writer H t.2.1.val false w)
    (hit : H.X.In w (cell t u d)) :
    ∃ j, Transfer L u d j true w := by
  obtain ⟨s,i,z,b,hs,_,hw,ev,unit⟩ := writer
  change s.2.2.val/128=2 at hw
  have same : t=s := by
    obtain ⟨_,_,_,_,_,loc⟩ := C.locate L.units hs hw ev unit
    cases loc with
    | @store k v e _ _ he _ _ =>
      rw [In,fp_unit unit,List.map_singleton,List.mem_singleton] at hit
      exact (same_cell L.launch hs L.warp hw hd he
        (show cell t u d=cell s v e from hit)).1
  subst s
  obtain ⟨_,_,_,_,hr,noisy,issued⟩ := H.issuer unit
  cases ev.symm.trans issued
  cases locate L.units L.warp L.checked ev unit hr noisy with
  | @store j v e hj hv he run pt =>
    rw [In,fp_unit unit,List.map_singleton,List.mem_singleton] at hit
    obtain ⟨_,rfl,rfl⟩ := same_cell L.launch L.launch L.warp L.warp hd he
      (show cell t u d=cell t v e from hit)
    exact ⟨j,.store hj run pt ev unit⟩

end Lachesis.FA4SplitContext.Corr.Fix.Block
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.Transfer.unique
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.Lane.classified
