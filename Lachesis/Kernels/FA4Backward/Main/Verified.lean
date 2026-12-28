import Kernels.FA4Backward.StreamSafe
import Kernels.FA4Backward.Main.ForwardProgress
import Kernels.FA4Backward.Main.GuardCore
import Kernels.FA4Backward.Main.LoadReadProtect
import Kernels.FA4Backward.Main.ReductionProtect
import Kernels.FA4Backward.Main.ExchangeTimeline
import Kernels.FA4Backward.Main.ExchangeProtect
import Kernels.FA4Backward.Main.ComputeValueSupplied
import Kernels.FA4Backward.Main.ComputeValueComputation

/-! # The main launch in its stream

Use the very same embedding of each thread for protection on a
prefix and for the values delivered on a complete execution. -/

namespace Lachesis.Backward.Main
open Front Setup

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {S : Launches}

theorem verified (D : Setup S) (H : History S) (ex : S.prog.Executes H.runs H.X) :
    Guarded H ∧ (S.prog.Complete H.runs → Confined D.c D.A.ℓ H.X → Computation D H) := by
  have ok : H.Sound := .inl ex
  obtain ⟨pos,emb,rounds⟩ := Cluster.rounds D ok
  have path : Load.Evidence D H pos := ⟨ex,fun {t} => emb t,plan.protocol emb rounds ok⟩
  have traffic := Traffic.loader emb
  have clock := Exchange.timeline path rounds
  refine ⟨Guard.guarded emb rounds ex path.proto ?_ ?_,
    fun hc cf => computed path hc traffic clock (Exchange.transfers path) cf (Written.stats D ok)⟩
  · intro c p e hp _ _ _
    by_cases loaded : Load.TileByte p ∨ Load.StatsByte p
    · exact traffic.protected path ok (fun _ => rounds) loaded
    by_cases query : 215040 ≤ p
    · exact Reduce.Shared.query_safe path query
    exact clock.protected path ⟨hp,by
      unfold Load.TileByte Load.StatsByte at loaded
      unfold Traffic.AreaDS
      omega⟩
  intro c r d e _ _ _
  exact Tensor.protect path rounds c r d

theorem safe (D : Setup S) : S.prog.Safe := by
  refine D.safe (fun H ex => (verified D H ex).1) ?_
  intro σ before t ht
  obtain ⟨_,emb,_⟩ := Cluster.rounds D σ.sound
  exact progress before emb ⟨ht⟩

theorem accounted : Accounted texts :=
  account (fun D H ex => (verified D H ex).1) (fun D H ex => (verified D H ex).2)

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.safe
#print axioms Lachesis.Backward.Main.accounted
