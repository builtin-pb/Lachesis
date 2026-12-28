import Kernels.FA4SplitContext.CopyShape
import Kernels.FA4SplitContext.CopyIndirect
import Kernels.FA4SplitContext.Units

/-! # Reading and writing the same strip with either form of the map -/
namespace Lachesis.FA4SplitContext.Tile.Strip
open Front Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {x : Buffer} {n row col h off r e y : Nat}
open Dispatch (Location)
variable {i cta : Nat} {z : H.E} {s g m l : List Location} {k : Nat} {v w : Val}

/-- The descriptor read in an indirect copy changes the index of the source
within the unit. It does not change how bytes are paired. -/
structure Moved (H : History c S p f a) (z : H.E) (s g m l : List Location) (k : Nat) : Prop where
  events : ∃ d e b v w, H.X.ev d = .unit z ⟨s,.read .weak (.feed .src) v⟩ ∧
    H.X.ev e = .unit z ⟨g,.copy d⟩ ∧ H.X.ev b = .unit z (.signal m (.mb 0 (-k)) w) ∧
    (l≠[] → ∃ f, H.X.ev f = .unit z ⟨l,.write .weak 0⟩)

theorem moved (U : H.Units)
    (hr : (H.runs t)[i]?=some (tileRec s g m l k v w))
    (issue : H.X.ev z=.own t (t,i) 0 (.issue .bulkMb)) : Moved H z s g m l k := by
  obtain ⟨ix,ev,_⟩ := U hr issue
  refine ⟨ix 0,ix 1,ix 2,v,w,ev 0 ⟨s,.read .weak (.feed .src) v⟩ rfl,
    ev 1 ⟨g,.copy 0⟩ rfl,ev 2 (.signal m (.mb 0 (-k)) w) rfl,?_⟩
  intro ne
  have ok : l.isEmpty=false := by simp [ne]
  exact ⟨_,ev 3 ⟨l,.write .weak 0⟩ (by simp [ok])⟩

theorem moved_indirect {a : Nat} {slot : List Location} {q : Val} (U : H.Units)
    (hr : (H.runs t)[i]?=some (indirectRec a slot s g m l k q v w))
    (issue : H.X.ev z=.own t (t,i) 0 (.issue .bulkMb)) : Moved H z s g m l k := by
  obtain ⟨ix,ev,_⟩ := U hr issue
  refine ⟨ix 1,ix 2,ix 3,v,w,ev 1 ⟨s,.read .weak (.feed .src) v⟩ rfl,
    ev 2 ⟨g,.copy 1⟩ rfl,ev 3 (.signal m (.mb 0 (-k)) w) rfl,?_⟩
  intro ne
  have ok : l.isEmpty=false := by simp [ne]
  exact ⟨_,ev 4 ⟨l,.write .weak 0⟩ (by simp [ok])⟩

end Lachesis.FA4SplitContext.Tile.Strip
