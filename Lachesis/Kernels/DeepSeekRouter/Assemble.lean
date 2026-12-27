import Kernels.DeepSeekRouter.Start
import Kernels.DeepSeekRouter.Timeline
import Kernels.DeepSeekRouter.Handoff
import Kernels.DeepSeekRouter.ProducerBound
import Kernels.DeepSeekRouter.Posting
import Kernels.DeepSeekRouter.Producer.SelectionResult
import Kernels.DeepSeekRouter.Selection.Received
import Kernels.DeepSeekRouter.HistogramRead

/-! # Recover the producer's outputs at publication -/

namespace Lachesis.Router.Cluster
open Front

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t : S.Thread} {T : Producer.Tracks H}

noncomputable def watch (F : Frame H) (Ps : ∀ t, Start H t) : Watch H :=
  let view := fun t ht => (survey (Ps t) ht).some
  ⟨F,Ps,view,fun _ ht => (Survey.all_met F ht view).1⟩

noncomputable def observer (F : Frame H) : Watch H :=
  watch F (fun t => (H.of_issued t (Intake (S:=S) t)).some)

namespace Watch
variable (D : Watch H)

theorem finished (pub : D.Published) (u : S.Thread) (hu : u.1.val = 0) :
    ∃ q k e, H.X.ev e = .own u q k .exit := by
  obtain ⟨t,⟨ht,_⟩,_⟩ := H.cluster_slot (by decide : 0 < 2048)
  obtain ⟨i,lo,_,_,_,_,ev⟩ := pub t ht
  have late : 10 < (D.view t ht).d.arrived t A.ℓ := by
    unfold Contribution.arrived Contribution.afterAtom
    split_ifs <;> decide
  exact H.grid_exit ht (D.past ht ev (late.trans_le lo)) hu

structure Inputs (V : Values A.ℓ) (weight : Nat → Nat) : Prop where
  pub : D.Published
  ticket : Tickets A.ℓ V.expert V.ticket
  counts : HistogramReads H V
  owns : ∀ t ht, (D.view t ht).d.ticket = V.ticket (slot t)
  active : ∀ t ht, slot t < 8*rows A.ℓ →
    (D.view t ht).d.high.bits = V.expert (slot t) ∧ (D.view t ht).d.low.bits = weight (slot t)

theorem assembled (E : Producer.Election T) (pub : D.Published) :
    ∃ V : Values A.ℓ, ∃ weight, E.Delivered V.expert weight ∧ D.Inputs V weight := by
  obtain ⟨expert,weight,del⟩ := E.delivered D.frame
    (E.delivered_all D.frame (D.finished pub)) (D.fresh E) (E.shared_read D.frame)
  have recv := D.received del pub
  let C : D.Tallied expert := ⟨pub,fun t ht ok => (recv t ht ok).1⟩
  exact ⟨C.values,weight,del,pub,C.tickets,C.reads,fun _ ht => (D.own_ticket ht).symm,recv⟩

end Watch
end Lachesis.Router.Cluster
