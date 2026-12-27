import Kernels.GatedDelta.Control
import Kernels.GatedDelta.History
import Proofs.Kit.ByLocation

/-! # From the per-location proofs to safety

Even a failed instruction can have effects. First rule those failures
out on issued paths, then use the path in which every step was valid
for the remaining checks. Empty footprints include an all-padded tile.
-/

namespace Lachesis.GatedDelta
open Front Exec

variable {k : KLaunch} {d : KDecoded}

theorem safe_of_histories (h : Setup k d) (n : Nat)
    (passes : ∀ H : History k d, (k.prog d).Executes H.runs H.X → ¬H.X.Failed)
    (length : ∀ H : History k d, (k.prog d).Executes H.runs H.X → (k.prog d).Runs H.runs →
      ∀ t, (H.runs t).length ≤ n)
    (phase : ∀ H : History k d, (k.prog d).Executes H.runs H.X → (k.prog d).Runs H.runs →
      ¬H.X.UnwaitedPhase)
    (empty : ∀ H : History k d, (k.prog d).Executes H.runs H.X → (k.prog d).Runs H.runs →
      H.X.Fed → ∀ {e}, ¬H.X.IsInit e → H.X.IsMemOp e → H.X.fp e = [] →
        H.X.Data e ∧ (H.X.Writes e → (H.X.wv e).owed = false))
    (cells : ∀ H : History k d, (k.prog d).Executes H.runs H.X → (k.prog d).Runs H.runs →
      ∀ {e l}, ¬H.X.IsInit e → H.X.IsMemOp e → H.X.In e l →
        H.X.Protected l ((k.prog d).Complete H.runs))
    (progress : ¬(k.prog d).Hangs) : (k.prog d).Safe := by
  refine Prog.safe_of ?_ ⟨n, ?_⟩ progress
  · rintro ⟨runs, hi, E, X, he, hx, fail⟩
    exact passes (History.of h hi he hx) he fail
  intro runs hr E X he ha hf
  let H := History.of h hr.issued he ha
  have nc : ∀ t, ((k.prog d).env t).NoCancel := h.noCancel
  obtain ⟨race, fed, valid, finish⟩ := he.checked ha (k.init_owed d)
    (he.noCancelIn nc hr.1) (empty H he hr) (cells H he hr)
  have ok : ¬X.Wrong := by
    rintro (r | ⟨i, ho, w, l, hrw, old⟩ | p | v | c | f)
    · exact race r
    · obtain ⟨_, hw⟩ := fed.source ha ho hrw
      rw [hw] at old
      cases old.1
    · exact phase H he hr p
    · exact valid v
    · exact he.noRetryCancel nc hr.1 c
    · exact hf f
  exact ⟨length H he hr, ok, fun done bad =>
    bad.elim ok (fun b => b.elim (finish done).1 (finish done).2)⟩

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.safe_of_histories
