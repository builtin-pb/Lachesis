import Kernels.GatedDelta.Claim
import Kernels.GatedDelta.Rebatch
import Kernels.GatedDelta.Answers
import Kernels.GatedDelta.HeapLoaded
import Kernels.GatedDelta.NumPairNums

namespace Lachesis.GatedDelta
open Front

/-- **Every complete execution leaves the rounded outputs and recurrent states and confines its writes.** -/
theorem results : ∀ d, decodeKernelText text = .ok d → ∀ k, Contract k → k.Admits d →
    ∀ runs, (k.prog d).Runs runs → (k.prog d).Complete runs → ∀ (E : Type) (X : Exec _ E), (k.prog d).Executes runs X → X.Admitted →
      (∀ b < B k, ∀ h < 32, Head k X b h) ∧ Confined k X := by
  intro d dec k hc ha runs hr done E X he hx
  let s : Setup k d := ⟨hc,ha,dec⟩
  let H : History k d := .of s hr.issued he hx
  refine ⟨fun b hb h hh => ?_,confined H he done⟩
  obtain ⟨σ,hσ,-,-,⟨K⟩⟩ := scene H he
  obtain ⟨c,hc,i,hi,rfl,rfl⟩ := s.cover hb hh
  have over := K.all_over done
  exact K.head hσ he done (c := ⟨c,hc⟩) hi (over.task hσ (K.flow hσ) he hi (fun ha _ _ _ _ hK hQ hβ hL => over.weights hσ (K.flow hσ) hi ha hK hQ hβ hL) (K.loaded_value hσ he done hi))

/-- **Other prompts do not enter the answer.** The actual outputs and final state also
satisfy the recurrence for this prompt in any other batch with the same inputs. -/
theorem rebatch : ∀ d, decodeKernelText text = .ok d → ∀ k, Contract k → k.Admits d →
    ∀ runs, (k.prog d).Runs runs → (k.prog d).Complete runs → ∀ (E : Type) (X : Exec _ E), (k.prog d).Executes runs X → X.Admitted →
      ∀ b < B k, ∀ k', Contract k' → ∀ b' < B k', SamePrompt k b k' b' → ∀ h < 32,
        ∃ O S, Stored k X b h O S ∧ Recurrence k' b' h O S := by
  intro d hd k hc ha runs hr done E X he hx b hb k' _ b' _ hp h hh
  obtain ⟨O, S, recurs, store⟩ := (results d hd k hc ha runs hr done E X he hx).1 b hb h hh
  exact ⟨O, S, store, hp.transfer hh recurs⟩

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.results
#print axioms Lachesis.GatedDelta.rebatch
