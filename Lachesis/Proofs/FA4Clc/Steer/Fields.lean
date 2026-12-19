import Proofs.Kit.Barriers.Continue.Locations
import Proofs.FA4Clc.Launch

/-! # All operand checks use the existing lower bound on dynamic storage -/

namespace Lachesis.FA4Clc.Proof

open Front Exec.Protocol Flow.Barriers

def fields := Footprints.audit description 200000 budget.liveness 232448 [5,6,7,8]

theorem Checked.progress {ℓ : KLaunch} {d : KDecoded} {g : Schedule Cut LocalWord Nat}
    {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} {t s}
    (ready : Checked d g) (test : fields d) (block : ℓ.block = (512,1,1)) (single : ℓ.cluster = (1,1,1)) (smem : 232448 ≤ ℓ.dyn)
    (maps : ∀ i ∈ [5,6,7,8], ∃ m ∈ FA4.mapAt ℓ d i, FA4.Tile m)
    (hr : (ℓ.prog d).Runs runs) (run : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s)
    (live : s.fault = false) (remain : Operands.Needed Footprints.pending d ℓ t s) : Operands.Needed Operands.pending d ℓ t s := by
  refine Footprints.progress test smem ?_ (ready.blocks ℓ block single) ready.ready hr run live remain
  intro n mem
  obtain ⟨i,hi,h⟩ := List.mem_filterMap.mp mem
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨m,hm,_⟩ := maps _ hi
  change FA4.mapAt ℓ d i = some m at hm
  simpa [FA4.mapAt,hp] using Option.isSome_iff_exists.mpr ⟨m,hm⟩

end Lachesis.FA4Clc.Proof
