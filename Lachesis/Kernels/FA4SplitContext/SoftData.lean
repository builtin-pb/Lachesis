import Kernels.FA4SplitContext.SoftTensor
import Kernels.FA4SplitContext.SoftActual

/-! # Tensor Memory locations of every score and packed probability -/

namespace Lachesis.FA4SplitContext
open Front Flow Prepare Tile
open Dispatch (Record Location)

theorem Tile.row_location {x tid a n d : Nat} (hd : d < n) :
    (rowCells x tid a n)[d]? = some (some 1,Loc.cell x (tid%128) (a+d)) := by
  rw [List.getElem?_eq_getElem (by simpa [rowCells] using hd)]
  simp [rowCells]

namespace Soft
open Corr.Fix (Block)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {B : Block c} {j i m u d n : Nat} {r : Record}
  {z : State} {P : Combine.Path H t (trace p f t B (actual H t B)) z n} {q : H.E}

theorem read_event (U : H.Units) (hj : j < size B) (hu : u < 2)
    (point : Combine.Point P i (atBlock p f t B j + sourceIndex j u))
    (hr : (H.runs t)[i]? = some r)
    (shape : (retrieve t (actual H t B) j (sourcePC j u) u).shape m r)
    (issue : H.X.ev q = .own t (t,i) 0 (.issue .tcLd)) (hd : d < 32) :
    ∃ y v, H.X.ev y = .unit q ⟨[(some 1,Loc.cell t.2.1.val (t.2.2.val%128)
        (stripe t.2.2.val (32*u)+d))],.read .weak (.feed .tmem) v⟩ ∧
      ∀ x, v = .num x → x < 2^32 → (actual H t B).raw j (32*u+d) = x := by
  rw [actual_load hj hu point hr shape hd]
  unfold retrieve at shape
  exact read_cell_event U hr shape issue (row_location hd)

theorem write_event (U : H.Units) (hj : j < size B) (hu : u < 2)
    (point : Combine.Point P i (atBlock p f t B j + storeIndex u))
    (hr : (H.runs t)[i]? = some r)
    (shape : (place t (actual H t B) j (storePC j u) u).shape m r)
    (issue : H.X.ev q = .own t (t,i) 0 (.issue .tcSt)) (hd : d < 16) :
    ∃ y, H.X.ev y = .unit q ⟨[(some 1,Loc.cell t.2.1.val (t.2.2.val%128)
        (stripe t.2.2.val (32+16*u)+d))],.write .weak ((actual H t B).cell j (16*u+d))⟩ ∧
      (actual H t B).cell j (16*u+d) < 2^32 := by
  rw [actual_store hj hu point hr shape hd]
  obtain ⟨vs,len,issued⟩ := shape
  exact write_cell_event U hr issued (by simpa [rowCells] using len) issue (row_location hd)

theorem store_match (hj : j < size B) (hu : u < 2)
    (point : Combine.Point P i (atBlock p f t B j + storeIndex u))
    (hr : (H.runs t)[i]? = some r)
    (shape : (place t (actual H t B) j (storePC j u) u).shape m r) :
    ∀ us ∈ r.unit, ∀ d < 16,
      (us[d]?).map Access.op = some (.write .weak ((actual H t B).cell j (16*u+d))) := by
  intro us h d hd
  rw [actual_store hj hu point hr shape hd]
  obtain ⟨vs,len,issued⟩ := shape
  obtain ⟨post,ws,rfl,_,at_⟩ := write_cell_shape issued (by simpa [rowCells] using len)
  obtain rfl : us = ws := List.mem_singleton.mp h
  obtain ⟨v,_,hv⟩ := at_ d _ (row_location hd)
  simp [hv,writeCell]

end Soft
end Lachesis.FA4SplitContext
