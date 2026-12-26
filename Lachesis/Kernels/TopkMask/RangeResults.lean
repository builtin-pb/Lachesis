import Kernels.TopkMask.RangeResult
import Proofs.Kit.Ordinary

/-! # From a selected key in one turn to every launch

A complete thread gives a complete sequence of turns. The selection
argument takes the reset facts only for earlier launches. A row whose
limit is the vocabulary size runs the copy pass and needs no key. -/

namespace Lachesis.TopkMask
open Front

theorem stores_of_selection
    (safe : ∀ S : Launches, S.Admits [text.program] → Contract S [text.program] → S.prog.Safe)
    (steps : ∀ {S : Launches} (H : History S), S.prog.Executes H.runs H.X →
      S.prog.Complete H.runs → ¬H.X.Failed → ∀ T : ∀ t, H.Trace t,
      (∀ t, (T t).path.count = (T t).seq.full.length) → ∀ κ : Fin S.launches.length,
      (∀ j < κ.val, Ready H.X j) →
      let l := S.launches[κ].ℓ
      Ready H.X κ.val ∧ ∀ r < rows l, k l r < vocab l →
        ∃ p, Kth (vocab l) (logit l r) (k l r) p ∧
          ∀ t : S.Thread, t.1 = κ → ∀ i < (T t).seq.count, assigned t i = r →
            ((T t).seq.atRow i).Pivot t r p) :
    ∀ S : Launches, S.Admits [text.program] → Contract S [text.program] →
      ∀ runs, S.prog.Runs runs → ∀ (E : Type) (X : Exec _ E), S.prog.Executes runs X → X.Admitted →
        Confined X S ∧ (S.prog.Complete runs → ∀ j g, S.launches[j]? = some g →
          Ready X j ∧ ∀ r < rows g.ℓ, Row X j g.ℓ r) := by
  intro S ha hc runs hi E X he hx
  let H := History.of hc ha hi.issued he hx
  refine ⟨H.layout.confined,?_⟩
  intro done j
  have clean : ¬H.X.Failed := hi.issued.not_failed (safe S ha hc).parts.1 he hx
  choose T full using H.complete he clean done
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro g found
    obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp found
    let κ : Fin S.launches.length := ⟨j,hj⟩
    have prior : ∀ i < κ.val, Ready H.X i := by
      intro i lt
      exact (ih i lt _ (List.getElem?_eq_getElem (lt.trans hj))).1
    obtain ⟨ready,select⟩ := steps H he done clean T full κ prior
    refine ⟨ready,?_⟩
    intro r hr
    obtain ⟨_,call⟩ := H.call κ
    rcases (call.limits r hr).2.eq_or_lt with eq|lt
    · exact H.trace_row he T full (κ := κ) (p := 0) hr
        (fun _ _ _ _ _ less => (less.ne eq).elim) (.inl eq)
    · obtain ⟨p,rank,pivot⟩ := select r hr lt
      exact H.trace_row he T full (κ := κ) hr
        (fun t ht i hi row _ => pivot t ht i hi row) (.inr rank)

end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.stores_of_selection
