import Kernels.SpeculativeTree.ChunkFailure
import Kernels.SpeculativeTree.FineComplete
import Kernels.SpeculativeTree.PlaneRead

/-! # No stopped thread without an exit

The same local conclusion applies to a stopped participant in a
prospective stall and to every participant of a complete execution. -/

namespace Lachesis.SpeculativeTree.History
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) (P : Fine.Plans H)

theorem stopped (ready : H.Ready) (t : S.Thread) (present : H.Present t)
    (cut : ∀ ht : t.1.val%3 = 2, (P.atThread t ht).lane.cut = (H.runs t).length)
    {z : Flow.State} (run : Run (S.prog.env t) (S.prog.env t).start (H.runs t) z)
    (stop : ∀ r y, ¬Valid (S.prog.env t) z r y) :
    ∃ q k e, H.X.ev e = .own t q k .exit := by
  by_cases walk : t.1.val%3 = 0
  · exact H.run_exit present (H.walk_exits walk) run stop
  by_cases chunk : t.1.val%3 = 1
  · exact H.run_exit present (Chunk.exits H.transfers ready chunk present) run stop
  have ht : t.1.val%3 = 2 := by omega
  exact Fine.exits P ht (cut ht) present run stop

theorem stopped_all (present : ∀ t, H.Present t)
    (cut : ∀ (t : S.Thread) (ht : t.1.val%3 = 2), (P.atThread t ht).lane.cut = (H.runs t).length)
    (complete : S.prog.Complete H.runs) (t : S.Thread) :
    ∃ q k e, H.X.ev e = .own t q k .exit := by
  obtain ⟨_,run,done⟩ := complete.run (complete.not_cancels H.no_cancel) t
  exact H.stopped P (.inl present) t (present t) (cut t) run
    (by intro r s; unfold Valid; rw [show (S.prog.env t).code[_]? = none from done]; exact id)

theorem bounded (present : ∀ t, H.Present t)
    (cut : ∀ (t : S.Thread) (ht : t.1.val%3 = 2), (P.atThread t ht).lane.cut = (H.runs t).length)
    (t : S.Thread) : (H.runs t).length ≤ 2^23 := by
  by_cases walk : t.1.val%3 = 0
  · exact H.walk_length walk (present t)
  by_cases chunk : t.1.val%3 = 1
  · exact Chunk.length H.transfers (.inl present) chunk (present t)
  have ht : t.1.val%3 = 2 := by omega
  exact Fine.length P ht (cut t ht)

end Lachesis.SpeculativeTree.History
