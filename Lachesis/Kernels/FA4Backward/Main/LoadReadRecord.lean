import Kernels.FA4Backward.Main.LoadReadOrder

/-! # Recovering the full dynamic read from a copy instruction -/

namespace Lachesis.Backward.Main.Load
open Front Setup

variable {S : Launches} {D : Setup S} {t : S.Thread} {m p r i : Nat}
    {q : Record} {st : List (Lachesis.Access Place Nat .unit)}
    {u : Lachesis.Access Place Nat .unit} {v : Val} {x : Buffer} {a : Tile}

private theorem first {ls ld lm lf : List Place} {n : Nat} {b w : Val}
    (hs : st ∈ (tileRec ls ld lm lf n b w).unit)
    (hu : u ∈ st) (op : u.op = .read .weak (.feed .src) v) :
    u.fp = ls := by
  obtain rfl := List.mem_singleton.mp hs
  rcases List.mem_append.mp hu with hu|hu
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl
    · rfl
    · cases op
    · cases op
  split at hu
  · simp at hu
  obtain rfl := List.mem_singleton.mp hu
  cases op

theorem tile_source (form : shape t (.tile D t a p r) m q) (hs : st ∈ q.unit)
    (hu : u ∈ st) (op : u.op = .read .weak (.feed .src) v) :
    q.own = [[.issue .bulkMb]] ∧ u.fp = Tile.sources D a := by
  obtain ⟨⟨_,rfl⟩,_⟩ := form
  unfold Tile.record at hs
  exact ⟨rfl,first hs hu op⟩

theorem bulk_source (form : shape t (bulk D t x i p r) m q) (hs : st ∈ q.unit)
    (hu : u ∈ st) (op : u.op = .read .weak (.feed .src) v) :
    q.own = [[.issue .bulkMb]] ∧ u.fp = D.localBytes t (source D t x i) 512 := by
  obtain ⟨⟨_,rfl⟩,_⟩ := form
  unfold record at hs
  exact ⟨rfl,first hs hu op⟩

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.bulk_source
#print axioms Lachesis.Backward.Main.Load.tile_source
