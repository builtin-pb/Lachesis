import Kernels.AllReduce.Progress
import Kernels.AllReduce.Failure
import Kernels.AllReduce.Memory
import Kernels.AllReduce.ResultValid
import Kernels.AllReduce.TransferNorm

/-! # Safety for any number of calls

The argument for a fully observed execution applies to any issued prefix. The separate argument for progress uses only its completed events. -/

namespace Lachesis.AllReduce
open Front Exec

variable {S : Launches} {C : Calls}

namespace History

variable (H : History S C) (full : S.prog.Executes H.runs H.X)

include full

theorem present (t : S.Thread) : H.Present t :=
  fun _ _ _ _ h => full.own_event h

theorem observed_paths :
    ∃ P : ∀ t, H.Prefix t, (∀ t, (P t).Aligned) ∧ Nonempty (PushPlans P) ∧ Nonempty (NormPlans P) := by
  obtain ⟨P,⟨K⟩,⟨N⟩⟩ := H.paths
  exact ⟨P,Meet.aligned P (H.present full) (Meet.plans K N),⟨K⟩,⟨N⟩⟩

theorem valid : (∀ t, (H.runs t).length ≤ 2^34) ∧ ¬H.X.Faulty := by
  obtain ⟨P,aligned,⟨K⟩,⟨N⟩⟩ := H.observed_paths full
  let ord : H.BlockOrdered := bar_ordered P aligned K N
  let T := (buffers P aligned K N).transfers full N
    (fun _ h => (Control.of_plans_norm_first P aligned K N ord h).symm)
    (fun _ h => Control.of_plans_grid P aligned K N ord h)
  obtain ⟨race,fed⟩ := T.memory K N (Control.of_plans_located P aligned K N ord)
  obtain ⟨inv,leak,wait⟩ := T.valid K N fed
  refine ⟨H.bounded P aligned K N (H.present full),?_⟩
  rintro ((bad|⟨_,obj,w,l,rf,left⟩|bad|bad|bad|bad)|bad|bad)
  · exact race bad
  · obtain ⟨_,eq⟩ := fed.source H.ok obj rf
    rw [eq] at left
    cases left.1
  · exact wait bad
  · exact inv bad
  · exact H.no_retry bad
  · exact clean P aligned K N bad
  · exact T.no_outside bad
  · exact leak bad

end History

theorem safe (hc : Contract C S [text.program,normText.program])
    (ha : S.Admits [text.program,normText.program]) : S.prog.Safe := by
  refine ⟨⟨2^34,?_⟩,progress hc ha⟩
  intro runs issued E G full ok
  obtain ⟨bound,clear⟩ := (History.of hc ha issued full ok).valid full
  exact ⟨bound,fun bad => clear (.inl bad),fun _ => clear⟩

#print axioms safe

end Lachesis.AllReduce
