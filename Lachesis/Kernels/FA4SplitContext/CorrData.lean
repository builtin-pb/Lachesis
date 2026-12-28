import Kernels.FA4SplitContext.FNumeric
import Kernels.FA4SplitContext.SoftTensor
import Kernels.FA4SplitContext.CorrTensorLane

/-! # The cell transcript at a visible Tensor Memory load -/
namespace Lachesis.FA4SplitContext
open Front Flow Prepare
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {i j m pc x tid col n addr : Nat}
  {r : Record} {w : Nat → Nat}

theorem Prepare.read_tensor_words (N : Numeric H) (U : H.Units)
    (hr : (H.runs t)[i]? = some r)
    (shape : (tcRead (S.prog.env t) pc addr (Tile.rowCells x tid col n) w).shape m r)
    (vis : H.Visible t i r) (ag : Agrees pc addr r) :
    ∀ us ∈ r.unit, ∀ k < (Tile.rowCells x tid col n).length,
      (us[k]?).map Access.op = some (.read .weak (.feed .tmem) (.num (readCell r k))) := by
  have mark : ∃ ins, ownAt H.runs t i 1 0 = some
      (.meet ((S.prog.env t).meet full m) ⟨pc,addr⟩ ins) := by
    rw [ownAt,hr]
    obtain ⟨s,u,rfl,rfl,h⟩ := shape
    rcases h with rfl|⟨rfl,_⟩ <;> exact ⟨u.ins,rfl⟩
  obtain ⟨ins,meet⟩ := mark
  obtain ⟨post,ws,rfl,_,cells⟩ := read_cell_shape shape
  obtain ⟨e,issue⟩ := vis (k:=0) (j:=0) rfl
  obtain ⟨ix,step,_⟩ := U hr issue
  intro us mem k hk
  obtain rfl : us=ws := List.mem_singleton.mp mem
  have atK : (Tile.rowCells x tid col n)[k]? = some (some 1,Loc.cell x (tid%128) (col+k)) := by
    rw [List.getElem?_eq_getElem hk]
    simp [Tile.rowCells]
  obtain ⟨v,hv⟩ := cells k _ atK
  obtain ⟨b,small,rfl⟩ := N.cell (step k _ hv) ⟨t,i,_,pc,addr,m,ins,issue,hr,ag,meet⟩
  simp [readCell,hv]
  exact (Nat.mod_eq_of_lt small).symm

variable {es : List (Entry Location)} {z : State} {P : Combine.Path H t es z n}

theorem Combine.Point.numeric (point : Combine.Point P i j) (active : ∀ x ∈ es, x.Active)
    (hr : (H.runs t)[i]? = some r) (nonempty : r ≠ ⟨[],[]⟩) :
    recordAt (H.runs t) j = r := by
  obtain ⟨k,x,place,hx,shape⟩ := Combine.at_point P point.upper hr nonempty
  have a := point.order place
  have b := place.order point
  obtain rfl : k=j := by omega
  exact point.record active hx hr shape

end Lachesis.FA4SplitContext

#print axioms Lachesis.FA4SplitContext.Prepare.read_tensor_words
