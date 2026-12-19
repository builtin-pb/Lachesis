import Proofs.FA4Clc.Steer.Local
import Proofs.FA4Clc.Steer.Products
import Proofs.FA4Clc.Steer.Storage
import Proofs.FA4Clc.Steer.Tiles
import Proofs.FA4Clc.Write.Checked

/-! # Local progress up to the first failure

An ordinary prefix already checks the allocation address and width.
Only the returned handle and the global outputs need information
from other threads to establish progress at a live instruction.
-/

namespace Lachesis.FA4Clc.Proof

open Exec.Protocol Prog Front Flow Flow.Barriers

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {s : State}
  (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
  (hr : (ℓ.prog d).Runs runs)
  (run : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s)
  (live : s.fault = false)
include hd hc hr run live

theorem next_of_grant
    (grant : ∀ {rem : Instr Nat → Bool},
      Operands.Needed (fun i => rem i && !GrantSlot.operation i) d ℓ t s → Operands.Needed rem d ℓ t s)
    (other : Operands.Needed Out.remaining d ℓ t s) :
    Exited ((ℓ.prog d).env t) s ∨ ∃ r y, Valid ((ℓ.prog d).env t) s r y := by
  obtain ⟨_,checked,walk,_⟩ := identified hd
  obtain ⟨_,ok⟩ := prepared walk
  have block := block_of hd hc.admits
  have warp : ℓ.nthreads % 32 = 0 := by simp [KLaunch.nthreads,block,PTX.vol]
  have blocks := checked.blocks ℓ block hc.cluster
  exact Operands.next checked.ready (FA4.of_decode defined hd) ok.slots warp hr run live
    (checked.progress (FA4.of_decode locations hd) block hc.cluster hc.smem hc.maps hr run live
      (Queries.progress hc.cluster checked.ready (FA4.of_decode queries hd) run live
        (grant (Products.progress (FA4.of_decode productsReady hd) hc.smem hc.arch blocks checked.ready hr run live
          (Tiles.progress (FA4.of_decode inbound hd) hc.admits (supplied hc.maps hc.inputs)
            hc.smem blocks checked.ready hr run live other)))))

theorem next_of_output
    (noFree : ¬∃ g x n, d.body[s.pc]? = some (g,.dealloc x n) ∧ g.eval ((ℓ.prog d).env t) s = some true)
    (other : Operands.Needed Out.remaining d ℓ t s) :
    Exited ((ℓ.prog d).env t) s ∨ ∃ r y, Valid ((ℓ.prog d).env t) s r y := by
  refine next_of_grant hd hc hr run live ?_ other
  intro rem
  obtain ⟨_,checked,_⟩ := identified hd
  have blocks := checked.blocks ℓ (block_of hd hc.admits) hc.cluster
  have test := (Bool.and_eq_true_iff.mp (FA4.of_decode checkedSlot hd)).1
  simp only [storage,Option.any_eq_true,Bool.and_eq_true] at test
  obtain ⟨a,seen,⟨⟨_,array,fit⟩,_⟩,good⟩ := test
  have legal : (nUnits a.columns).isSome := by rw [(GrantSlot.found seen).2.2]; rfl
  have space := Footprints.bytes (c := t.1) (t := t.2) (w := .sp .shared)
    (Footprints.array_holds blocks.single array hc.smem) (.inl rfl) fit
  exact GrantSlot.progress_of_free checked.ready blocks good legal space hr run live
    (fun site on => False.elim (noFree ⟨_,_,_,site,on⟩))

theorem failed_line (stuck : NoStep ((ℓ.prog d).env t) s) :
    (∃ g x n, d.body[s.pc]? = some (g,.dealloc x n) ∧ g.eval ((ℓ.prog d).env t) s = some true) ∨
    (∃ g i, d.body[s.pc]? = some (g,i) ∧ g.eval ((ℓ.prog d).env t) s = some true ∧ (Out.sources i).isSome) := by
  apply or_iff_not_imp_left.mpr
  intro noFree
  by_contra absent
  obtain ⟨_,cert⟩ := Out.certificate hd
  have other : Operands.Needed Out.remaining d ℓ t s := by
    intro g i site on left
    exact False.elim (absent ⟨g,i,site,on,cert.left site left⟩)
  obtain ⟨r,y,step⟩ := (next_of_output hd hc hr run live noFree other).resolve_left stuck.1
  exact stuck.2 r y step

#print axioms failed_line
end Lachesis.FA4Clc.Proof
