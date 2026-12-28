import Kernels.FA4SplitContext.SoftRecord

/-! # Words of a Tensor Memory or ordinary store record

Outside a completed data access, a transcript entry carries an
arbitrary number and has no asserted interpretation. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow
open Dispatch (Record Location)
variable {r : Record} {i v : Nat}

def readCell (r : Record) (i : Nat) :=
  match ((r.unit[0]?).bind (·[i]?)).map Access.op with
  | some (.read _ _ (.num x)) => x%2^32
  | _ => 0

def writeCell (r : Record) (i : Nat) :=
  match ((r.unit[0]?).bind (·[i]?)).map Access.op with
  | some (.write _ x) => x
  | _ => 0

def readWord (r : Record) (i : Nat) :=
  match (r.own[0]?).bind (·[i]?) with
  | some (.acc ⟨_,.read _ _ (.num x)⟩) => x
  | _ => 0

def storeWord (r : Record) (i : Nat) :=
  match (r.own[0]?).bind (·[i]?) with
  | some (.acc ⟨_,.write _ x⟩) => x
  | _ => 0

theorem readCell_small (r : Record) (i : Nat) : readCell r i < 2^32 := by
  unfold readCell; split
  · exact Nat.mod_lt _ (by decide)
  decide

theorem readCell_eq (h : ((r.unit[0]?).bind (·[i]?)).map Access.op =
    some (.read .weak (.feed .tmem) (.num v))) (lt : v < 2^32) : readCell r i = v := by
  rw [readCell,h]
  exact Nat.mod_eq_of_lt lt

theorem writeCell_eq (h : ((r.unit[0]?).bind (·[i]?)).map Access.op =
    some (.write .weak v)) : writeCell r i = v := by rw [writeCell,h]

theorem readWord_eq {fp : List Location}
    (h : (r.own[0]?).bind (·[i]?) = some (.acc ⟨fp,.read .weak .ret (.num v)⟩)) :
    readWord r i = v := by rw [readWord,h]

theorem storeWord_eq {fp : List Location}
    (h : (r.own[0]?).bind (·[i]?) = some (.acc ⟨fp,.write .weak v⟩)) :
    storeWord r i = v := by rw [storeWord,h]

end Lachesis.FA4SplitContext.Prepare
