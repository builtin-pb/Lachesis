import Kernels.DeepSeekRouter.Conflict
import Kernels.DeepSeekRouter.Termination
import Kernels.DeepSeekRouter.Sync.Values

/-! # Safety of the two-grid call

The same history arguments apply to an issued prefix, a completed run,
and the part of a purported stall that has already executed. -/

namespace Lachesis.Router
open Front Exec Cluster

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}

theorem Cluster.Watch.supplied (D : Watch H) : FromStores D :=
  ⟨D.vector_value,D.lookup_value⟩

namespace History
variable (H : History g S A B)

theorem frame (full : S.prog.Executes H.runs H.X) : Frame H :=
  Frame.whole (fun _ _ _ _ _ hit => full.own_event hit)

theorem left (full : S.prog.Executes H.runs H.X) (complete : S.prog.Complete H.runs)
    (t : S.Thread) (ht : t.1.val = 1) : ∃ q k e, H.X.ev e = .own t q k .exit :=
  H.exits (H.frame full) Watch.supplied full complete t ht

theorem safe (full : S.prog.Executes H.runs H.X) :
    (∀ t, (H.runs t).length ≤ 2^26) ∧ ¬H.X.Wrong ∧ (S.prog.Complete H.runs → ¬H.X.Faulty) := by
  obtain ⟨_,⟨E⟩⟩ := H.selection
  let D := observer (H.frame full)
  have health (t) := D.health E D.supplied t (fun _ _ _ _ hit => full.own_event hit)
  have good : ¬H.X.Wrong := by
    rintro (race|⟨i,stale⟩|phase|invalid|retry|⟨e,t,q,k,he⟩)
    · exact D.no_race E D.supplied (fun _ _ _ h => D.scan_safe h) (fun _ _ _ h => D.offsets_safe h) race
    · exact H.no_leftover (D.defined E) i stale
    · exact H.valid.2.2 phase
    · exact H.valid.1 invalid
    · exact H.no_retry retry
    exact (health t).2 e q k he
  refine ⟨fun t => (health t).1,good,?_⟩
  intro complete
  apply D.not_faulty _ good
  intro t ht
  obtain ⟨q,k,e,ev⟩ := H.left full complete t ht
  obtain ⟨_,_,rfl,_⟩ := H.own ev
  exact ⟨_,_,_,ev⟩

end History

theorem launch_safe (ha : S.Admits (programs g)) (contract : Contract g S (programs g)) :
    S.prog.Safe := by
  obtain ⟨a,b,hl,hd,hc⟩ := contract
  constructor
  · refine ⟨2^26,?_⟩
    intro runs hi E X he hx
    exact (History.of hc hl hd ha hi he hx).safe he
  intro hangs
  obtain ⟨σ⟩ := Stall.of_hangs hc hl hd ha hangs
  exact σ.impossible_stall Watch.supplied

end Lachesis.Router

#print axioms Lachesis.Router.launch_safe
