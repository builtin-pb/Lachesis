import Kernels.SpeculativeTree.ChunkExit
import Kernels.SpeculativeTree.WalkRun

/-! # Failure events must belong to their issuing thread's path -/
namespace Lachesis.SpeculativeTree.History
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch}

theorem no_fail (H : History S programs n calls) (present : ∀ t, H.Present t)
    (G : Chunk.Transfers H)
    (final : ∀ {t : S.Thread}, t.1.val%3 = 2 → ∀ ⦃e : H.E⦄ ⦃q k⦄,
      H.X.ev e = .own t q k .fail → False) :
    ¬H.X.Failed := by
  rintro ⟨e,t,q,k,he⟩
  by_cases hw : t.1.val%3 = 0
  · obtain ⟨_,_,_,ok,hit⟩ := H.walk_seen hw he
    exact Bool.false_ne_true (ok.clean.symm.trans (StepOut.fails_iff.mpr hit.mem))
  by_cases hc : t.1.val%3 = 1
  · exact Chunk.no_fail G (.inl present) hc (present t) he
  exact final (by omega) he

end Lachesis.SpeculativeTree.History
#print axioms Lachesis.SpeculativeTree.History.no_fail
