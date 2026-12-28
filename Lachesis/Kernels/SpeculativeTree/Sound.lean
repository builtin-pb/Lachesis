import Kernels.SpeculativeTree.Stop
import Kernels.SpeculativeTree.GlobalRead
import Kernels.SpeculativeTree.GlobalRace
import Kernels.SpeculativeTree.GlobalFed
import Kernels.SpeculativeTree.StoreSeen
import Kernels.SpeculativeTree.ChunkValid
import Kernels.SpeculativeTree.ChunkLifetime
import Kernels.SpeculativeTree.ChunkPrivateSafe

/-! # All faults at any issued prefix -/

namespace Lachesis.SpeculativeTree.History
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch}

theorem sound_run (H : History S programs n calls) (present : ∀ t, H.Present t)
    (P : Fine.Plans H) (ok : P.Aligned)
    (cut : ∀ (t : S.Thread) (ht : t.1.val%3 = 2), (P.atThread t ht).lane.cut = (H.runs t).length)
    (shared : ∀ κ : Nat, κ%3 = 2 → ∀ c nm b,
      ¬H.X.RaceAt (some κ,.byte nm (some (c,none)) b) ∧
      H.X.FedAt (some κ,.byte nm (some (c,none)) b)) :
    (∀ t, (H.runs t).length ≤ 2^23) ∧ ¬H.X.Faulty := by
  have R : H.Ready := .inl present
  have clear (l : Location) : ¬H.X.RaceAt l ∧ H.X.FedAt l := by
    by_cases g : H.X.space l = .global
    · have rd : H.Readers := H.readers present P cut
      have wr : H.Writers := H.writers R P ok
      exact ⟨H.global_no_race rd wr R g,H.global_fed rd wr R g⟩
    exact H.private_safe H.transfers R shared l g
  have fed : H.X.Fed := fun l => (clear l).2
  obtain ⟨inv,leak,wait⟩ := H.valid fed
  refine ⟨H.bounded P present cut,?_⟩
  rintro ((⟨l,race⟩|⟨_,obj,w,l,rf,left⟩|bad|bad|bad|bad)|bad|bad)
  · exact (clear l).1 race
  · obtain ⟨_,eq⟩ := fed.source H.ok obj rf
    rw [eq] at left
    cases left.1
  · exact wait bad
  · exact inv bad
  · exact H.no_retry bad
  · exact H.no_fail present H.transfers (fun ht _ _ _ => Fine.no_fail P ht (cut _ ht)) bad
  · exact H.no_outside bad
  · exact leak bad

end Lachesis.SpeculativeTree.History
