import Proofs.FA4Clc.Steer.Result
import Proofs.FA4Clc.Steer.Accepted
import Proofs.Kit.Barriers.Visits.Agreement

/-!
# The actual vector response justifies the masks at the load destinations
-/

namespace Lachesis.FA4Clc.Proof
open Exec.Protocol Flow Flow.Barriers Mailbox Front
variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}

variable {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat}

theorem peers (hd : decodeKernelText text = .ok d) (block : Warp.Blk ℓ)
    (ha : ℓ.Admits d) (hr : (ℓ.prog d).Runs runs)
    (hx : (ℓ.prog d).ExecutesUpTo runs G) (adm : G.Admitted)
    (h : Facts G tape) (loads : LoadedPrefix G tape stop)
    (le : ∀ t, stop t ≤ (runs t).length) :
    Warp.Common (masks d) tape stop := by
  obtain ⟨g,_,walk,_⟩ := identified hd
  obtain ⟨p,ok⟩ := prepared walk
  obtain ⟨win,index,_,R⟩ := h.reads
  choose v hv using R.history hx adm
  exact R.common hv loads le (fun _ _ => rfl) (fun _ _ => rfl) (FA4.of_decode checkedMasks hd)
    block ha ok.names ok.clean hr hx adm

#print axioms peers
end Lachesis.FA4Clc.Proof
