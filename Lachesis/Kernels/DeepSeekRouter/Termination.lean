import Kernels.DeepSeekRouter.Reconstruct
import Kernels.DeepSeekRouter.Cluster.Unpublished
import Kernels.DeepSeekRouter.Sync.Progress
import Kernels.DeepSeekRouter.Sync.Outside

/-! # Finite runs and progress for both launches -/

namespace Lachesis.Router
open Front Exec Cluster

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {P : Producer.Tracks H} {t : S.Thread}

theorem Cluster.Watch.health (D : Watch H) (E : Producer.Election P) (supply : FromStores D)
    (t : S.Thread) (present : H.Present t) :
    (H.runs t).length ≤ 2^26 ∧ ∀ (e : H.E) q k, H.X.ev e ≠ .own t q k .fail := by
  by_cases producer : t.1.val = 0
  · exact E.health D.frame producer present
  have ht : t.1.val = 1 := by have := (H.coords t).1; omega
  by_cases pub : D.Published
  case neg => exact D.health_early pub ht present
  obtain ⟨_,_,_,C⟩ := D.assembled E pub
  obtain ⟨_,tail⟩ := (D.path t).suffix
  obtain ⟨U,R,n,clear,_,bound,w⟩ := C.walk supply ht tail
  constructor
  · rw [← U.whole clear present]
    exact (U.upper w).trans bound
  intro e q k he
  obtain ⟨i,_,rfl,_⟩ := H.own he
  obtain ⟨mem,hit⟩ := U.observed (U.aligned_of_present clear present) he w
  exact Bool.false_ne_true ((R.clean H ht mem).symm.trans (StepOut.fails_iff.mpr hit.mem))

theorem History.selection (H : History g S A B) : ∃ P : Producer.Tracks H, Nonempty (Producer.Election P) :=
  ⟨fun t => (H.of_issued t (Producer.Allow (S:=S) t)).some,Producer.election _⟩

theorem History.stops (F : Frame H) (supply : ∀ D : Watch H, FromStores D)
    (t : S.Thread) : H.Stops t := by
  by_cases producer : t.1.val = 0
  · exact Producer.stops F producer
  have ht : t.1.val = 1 := by have := (H.coords t).1; omega
  intro present z run stop
  obtain ⟨Ps,tail⟩ := H.pick (fun t => Intake (S:=S) t) run
  let D := watch F Ps
  have pub := D.terminal ht present tail stop
  obtain ⟨_,⟨E⟩⟩ := H.selection
  obtain ⟨_,_,_,C⟩ := D.assembled E pub
  obtain ⟨U,R,_,clear,ending,_,w⟩ := C.walk (supply D) ht tail
  have fin := U.finishes w R.has_exit (fun _ h => R.clean H ht h)
  exact U.exit present (U.ended (U.whole clear present) ending stop fin) fin

theorem History.exits (F : Frame H) (supply : ∀ D : Watch H, FromStores D)
    (full : S.prog.Executes H.runs H.X) (complete : S.prog.Complete H.runs)
    (t : S.Thread) (_ht : t.1.val = 1) : ∃ q k e, H.X.ev e = .own t q k .exit :=
  H.complete_exit full complete t (H.stops F supply t)

theorem Stall.impossible_stall (σ : Stall g S A B) (supply : ∀ D : Watch σ.H, FromStores D) : False := by
  obtain ⟨k,hk,ρ⟩ := σ.round (fun t => σ.H.stops σ.frame supply t)
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · obtain ⟨_,⟨E⟩⟩ := σ.H.selection
    exact σ.producer_impossible ρ E (fun _ ht => E.clear σ.frame ht)
  let D := observer σ.frame
  exact σ.cluster_impossible ρ (fun t ht => ⟨D.path t,⟨D.view t ht⟩,D.clear t ht⟩)

end Lachesis.Router
