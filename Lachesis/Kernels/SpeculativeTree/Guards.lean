import Kernels.SpeculativeTree.PathFacts
import Kernels.SpeculativeTree.Sizes

/-! # The E-bound-store edit on the pure walk

For any coins, including arbitrary supplied bit patterns, substituting
the row computation agrees with the old index lookup. Filtering the
prediction indices and draft destinations by the two store guards is
the identity. This includes the last prediction in final. -/

namespace Lachesis.SpeculativeTree.Batch.Inputs
open Front

theorem guards {x : Batch} {k : KLaunch} (h : x.Inputs k) {b : Nat} (hb : b < x.size)
    (u : Coins) :
    let w := walk (x.tree b) x.single x.acc u (x.depth-1) 0
    let rows := (0 :: w.accepted).map (x.row b)
    let marks := w.rejected.map fun q => x.cell b q.1 q.2
    (∀ i ∈ rows, k.Holds (x.addr .index i) 8 i) ∧
    rows.filter (· < x.rows) = rows ∧
    marks.filter (· < x.rows * x.vocab) = marks ∧
    x.row b w.stop < x.rows := by
  let w := walk (x.tree b) x.single x.acc u (x.depth-1) 0
  have f : PathFacts 0 x.nodes x.vocab (x.depth-1) w := pathFacts (h.trees b hb) h.sizes.2.2.1
  have bounded : ∀ i ∈ (0 :: w.accepted).map (x.row b), i < x.rows := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    apply row_lt hb
    rcases List.mem_cons.mp hp with rfl|hp
    · exact h.sizes.2.2.1
    · exact f.inside _ hp
  refine ⟨fun i hi => h.indices _ (bounded i hi), List.filter_eq_self.mpr ?_,
    List.filter_eq_self.mpr ?_, row_lt hb f.stop⟩
  · exact fun i hi => decide_eq_true (bounded i hi)
  · intro i hi
    obtain ⟨⟨p,z⟩,hm,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hp,hz,_⟩ := f.marks _ _ hm
    exact decide_eq_true (cell_lt hb hp hz)

end Lachesis.SpeculativeTree.Batch.Inputs
#print axioms Lachesis.SpeculativeTree.Batch.Inputs.guards
