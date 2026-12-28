import Kernels.SpeculativeTree.Sample
import Kernels.SpeculativeTree.Results
import Kernels.SpeculativeTree.Guards
import Kernels.SpeculativeTree.Sound
import Kernels.SpeculativeTree.Outputs
import Kernels.SpeculativeTree.Progress
import Kernels.SpeculativeTree.ChunkFinalSafety
import Kernels.SpeculativeTree.FinePhaseFull

/-! # Stream safety and values

`History.writer` bounds destinations even before the read replies have
been determined. That lets `History.fine_transfers` recover the global
inputs to the last grid. `Fine.Plans.aligned` then follows shared memory
one barrier at a time. At a possible stall it covers all stores and
barriers already visible. With every event present it covers the
whole issued prefix, which is enough for both safety and values. -/

namespace Lachesis.SpeculativeTree
open Front

/-- Safe and realizable at all sizes, even when grids start early. -/
theorem claim : LaunchesClaim texts Contract := by
  refine ⟨programs, decoded, marked, ⟨_, sample_call.1, 1, _, sample_call.2⟩, ?_⟩
  intro S ha hc
  suffices safe : S.prog.Safe from ⟨safe, runs_of_safe hc ha decoded_each bodies safe⟩
  obtain ⟨n,calls,stream⟩ := hc
  refine ⟨⟨2^23,?_⟩,?_⟩
  · intro runs hi E X he hx
    let H := History.of stream checked ha hi he hx
    have present : ∀ t, H.Present t := fun _ _ _ _ _ h => he.own_event h
    have ready : H.Ready := .inl present
    obtain ⟨P⟩ := Fine.plans H
    have G := H.fine_transfers ready
    have full : Fine.Complete P := fun t ht => P.full G ready ht (present t)
    obtain ⟨bound,clear⟩ := H.sound_run present P (P.aligned G ready) full (P.shared_safe full)
    exact ⟨bound,fun bad => clear (.inl bad),fun _ => clear⟩
  · intro hang
    obtain ⟨σ⟩ := Stall.of_hangs stream ha hang
    obtain ⟨P⟩ := Fine.plans σ.H
    have G := σ.H.fine_transfers σ.accepts
    exact σ.impossible P (P.aligned G σ.accepts)
      (fun _ ht => P.full G σ.accepts ht) (fun _ ht _ _ _ _ => P.before G σ.accepts ht)

/-- Exactly the specified global stores, including their sources and
values. Reading predictions at the filled path indices in order gives
`emitted`. See `law` in Law.lean and `zero_weight` in Zero.lean for one request. -/
theorem results : ∀ ds, texts.mapM (decodeKernelText · (dependent := true)) = .ok ds →
    ∀ (S : Launches) n calls, Stream S ds n calls → S.Admits ds →
    ∀ runs, S.prog.Issued runs → ∀ (E : Type) (X : Exec _ E), S.prog.Executes runs X → X.Admitted →
      Outputs X n calls (S.prog.Complete runs) := by
  intro ds h
  obtain rfl := Except.ok.inj (h.symm.trans decoded)
  intro S n calls stream ha runs hi E X he hx
  let H := History.of stream checked ha hi he hx
  have present : ∀ t, H.Present t := fun _ _ _ _ _ h => he.own_event h
  have ready : H.Ready := .inl present
  obtain ⟨P⟩ := Fine.plans H
  have G := H.fine_transfers ready
  have full : Fine.Complete P := fun t ht => P.full G ready ht (present t)
  exact H.outputs ready P (P.aligned G ready) (H.stopped_all P present full)

end Lachesis.SpeculativeTree

#print axioms Lachesis.SpeculativeTree.walkText.decoded
#print axioms Lachesis.SpeculativeTree.chunkText.decoded
#print axioms Lachesis.SpeculativeTree.finalText.decoded
#print axioms Lachesis.SpeculativeTree.sample_call
#print axioms Lachesis.SpeculativeTree.claim
#print axioms Lachesis.SpeculativeTree.results
#print axioms Lachesis.SpeculativeTree.supplied_eq_ideal
#print axioms Lachesis.SpeculativeTree.zero_weight
#print axioms Lachesis.SpeculativeTree.law
