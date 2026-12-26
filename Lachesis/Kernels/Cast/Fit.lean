import Kernels.Cast.Sample
import Proofs.Kit.Realizable

/-! # Safety suffices for a complete execution -/

namespace Lachesis.Cast
open Front Exist PlacedMaps text

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem no_tiles : mapsAt [] [] program := by decide +kernel

private theorem counts : program.body.all fun p => match p.2 with
    | .bar _ x f => (x matches .imm _) && (f matches .sync | .arrive) | _ => true := by decide +kernel

theorem fit {ℓ : KLaunch} (ha : ℓ.Admits program) (h : Contract ℓ program) : Fit (ℓ.prog program) := by
  have maps : ℓ.maps = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun p hp => ?_
    obtain ⟨-,⟨q,n,mem,lo,hi,-⟩,-⟩ := ha.maps p hp
    have sizes : ∀ p ∈ program.params, p.size = 8 := by decide +kernel
    have := sizes q (List.of_mem_zip mem).1
    omega
  exact fit_of_decoded decoded h.cluster rfl (counts_of_immediate counts) (syncs_of_immediate counts)
    (by simp [Realizable.Elements,maps]) (of_mapsAt no_tiles (by simp))

#print axioms fit
end Lachesis.Cast
