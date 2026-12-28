import Kernels.SpeculativeTree.ChunkSum
import Kernels.SpeculativeTree.ChunkMax

namespace Lachesis.SpeculativeTree.Chunk

theorem Trace.correct {d : Nat → Trace} {x : Batch} {b c : Nat}
    (h : ∀ u < 1024, (d u).Fits x b c u)
    (hm : Matched d) (hs : Shared d) (hc : c < x.chunks) (hw : x.chunks ≤ 512) :
    Correct (d 0) x b c :=
  ⟨result_sum h hm hs 0 (by decide), result_sum h hm hs 1 (by decide),
    result_max h hm hs (hc.trans_le hw)⟩

end Lachesis.SpeculativeTree.Chunk
#print axioms Lachesis.SpeculativeTree.Chunk.Trace.correct
