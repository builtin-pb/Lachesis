import Proofs.FA4Clc.Steer.Answer
import Proofs.FA4Clc.Issued

/-!
# Progress over all schedules

Only a started CTA owes a response to its peers. The cancellation
stream bounds its number of tiles. The signed guards then bound the
work on each tile, including one whose causal count is nonpositive.
-/

namespace Lachesis.FA4Clc.Proof

open Exec.Protocol Prog Front Flow Flow.Barriers

variable {ℓ : KLaunch} {d : KDecoded} (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
include hd hc

theorem responds : (ℓ.prog d).Responds := by
  classical
  obtain ⟨g,checked,walk,_,_,_,extra,_⟩ := identified hd
  have block := block_of hd hc.admits
  intro runs hr E G he D hang exit H hp adm
  choose tape prefer using fun t => prefer_exit (hr.1 t)
  obtain ⟨name,inj,onto,hn,_⟩ := id he
  obtain ⟨stop,A,ends,_⟩ := restricted hd block hc.cluster hc.maps hc.admits hr tape he checked walk hang hp adm inj hn
  have ex := fun t free done => prefer t (exit t free done)
  exact answer hd block hc.cluster hc.admits checked extra hr he hang hp adm inj onto hn ex A ends

theorem advances {runs} (hr : (ℓ.prog d).Runs runs) {E : Type} {G : Exec _ E}
    (he : (ℓ.prog d).Executes runs G) (adm : G.Admitted) :
    ∀ t, (runs t).length ≤ bound ℓ d ∧
      ∀ s, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s →
        Exited ((ℓ.prog d).env t) s ∨ ∃ r s', Valid ((ℓ.prog d).env t) s r s' := by
  classical
  have block := block_of hd hc.admits
  obtain ⟨g,checked,walk,_⟩ := identified hd
  have nc := checked.ready.coherent hr he
  choose tape prefer using fun t => prefer_exit (hr.1 t)
  obtain ⟨name,inj,_,hn,_⟩ := he.upTo
  have A := admitted hd block hc.cluster hc.maps hc.admits hr tape he checked walk adm inj hn
  have resources := A.resources hd block hc.cluster hc.admits hc.smem checked hr he adm nc prefer
  intro t
  refine ⟨A.length t,?_⟩
  intro s run
  exact next_of_grant hd hc hr run (resources.clean run)
    (resources.allocation run (resources.clean run))
    (Out.progress hd hc hc.admits hc.smem checked block walk hc.maps hr he adm resources.clean run)

theorem defined_steps : ¬(ℓ.prog d).Undefined := by
  intro ub
  obtain ⟨runs,hr,⟨t,s,hs,hx,hv⟩,E,G,he,adm⟩ := ordinary hd hc ub
  obtain ⟨r,s',step⟩ := ((advances hd hc hr he adm t).2 s hs).resolve_left hx
  exact hv r s' step

#print axioms responds
#print axioms advances
#print axioms defined_steps
end Lachesis.FA4Clc.Proof
