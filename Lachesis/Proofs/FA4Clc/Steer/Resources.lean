import Proofs.Kit.Barriers.Handles.History
import Proofs.Kit.Barriers.Handles.Publication
import Proofs.Kit.Barriers.Visits.Fault
import Proofs.FA4Clc.Steer.Storage
import Proofs.FA4Clc.Steer.Redistribute

/-! # The allocator, its handle and the warp registers -/

namespace Lachesis.FA4Clc.Proof

open Front Exec.Protocol Flow Flow.Barriers

def groupStorage (l : Loc) : Prop :=
  (l matches .meet .. | .wg .. | .alloc ..) ∨ ∃ c, l ∈ GrantSlot.span "__dynamic_shmem__0" c 280

structure Resources (d : KDecoded) (ℓ : KLaunch)
    (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc))
    {E : Type} (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) : Prop where
  clean : ∀ {t s}, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s → s.fault = false
  allocation : ∀ {t s} {rem : Instr Nat → Bool},
    Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s → s.fault = false →
      Operands.Needed (fun i => rem i && !GrantSlot.operation i) d ℓ t s → Operands.Needed rem d ℓ t s
  protect : ∀ {l}, groupStorage l → G.Protected l ((ℓ.prog d).Complete runs)

variable {d : KDecoded} {ℓ : KLaunch}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {g : Schedule Cut LocalWord Nat} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}

theorem Checked.resources {C : Warp.Cert} {special : Flow.Line → Bool}
    (checked : Checked d g) (test : storage d) (groups : rounds d)
    (block : ℓ.block = (512,1,1)) (single : ℓ.cluster = (1,1,1)) (smem : 232448 ≤ ℓ.dyn) (hr : (ℓ.prog d).Runs runs)
    (he : (ℓ.prog d).Executes runs G) (adm : G.Admitted) (nc : ∀ e, ¬G.IsNc e)
    (ok : C.covers special d) (other : ∀ g z, special (g,z) → z.mask = none)
    (common : Warp.Common C tape (fun t => (runs t).length)) (delivery : Delivers ℓ G)
    (prefer : ∀ t, (∃ s, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s ∧
      Exited ((ℓ.prog d).env t) s) → Exited ((ℓ.prog d).env t) ((tape t).st (runs t).length)) :
    Resources d ℓ runs G := by
  simp only [storage,Option.any_eq_true,Bool.and_eq_true] at test
  obtain ⟨a,seen,⟨⟨x,array,fit⟩,order⟩,good⟩ := test
  obtain ⟨id,fresh⟩ := freshBarrier order
  have blocks := checked.blocks ℓ block single
  have addr : ∀ t, a.address = (description.crew.memberAt (ℓ := ℓ) (fun _ _ => 0) t).inp.base+280 :=
    fun _ => (GrantSlot.found seen).2.1
  have A := GrantSlot.verified (tape := tape) good blocks checked.ready hr addr
  have legal : (nUnits a.columns).isSome := by rw [(GrantSlot.found seen).2.2]; rfl
  have free : Warp.FreeAgrees ℓ d runs := A.agrees he adm fresh delivery common hr ok other
  refine ⟨fun run => common.noFault hr ok other free A.unpaired A.width he adm run,
    ?_,?_⟩
  · intro t s rem run live
    have space := Footprints.bytes (c := t.1) (t := t.2) (w := .sp .shared)
      (Footprints.array_holds blocks.single array smem) (.inl rfl) fit
    exact GrantSlot.progress checked.ready blocks good addr legal space fresh delivery hr he adm run live
  rintro l (group | ⟨j,hit⟩)
  · cases l <;> try contradiction
    case meet => exact Warp.protect_meet blocks.unpaired hr he adm _ _ _
    case alloc => exact A.allocator he adm fresh delivery hr prefer _
    case wg => exact registerWords checked groups block single hr he adm _ _
  exact A.protected he adm fresh delivery nc hit _

#print axioms Checked.resources
end Lachesis.FA4Clc.Proof
