import Kernels.FA4Backward.Main.LoadLoop
import Kernels.FA4Backward.Main.LoadPoints

/-! # Agreement of the loader lanes

Prove congruence of the route projection with the body left abstract.
Equality of the two loop ranges follows from equality of the CTA. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Script

set_option maxHeartbeats 460000
set_option maxRecDepth 4096

variable {S : Launches} {t u : S.Thread}

private theorem iterations_agree {A : Type} {g h : A → List Act}
    (eq : ∀ i, (g i).filterMap point = (h i).filterMap point)
    (l : List A) : (l.flatMap g).filterMap point = (l.flatMap h).filterMap point := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact both (eq i) ih

theorem actions_agree (D : Setup S) (e : SameWarp t u) (i k k' : Nat) (eq : k = k') :
    (actions D t i k).filterMap point = (actions D u i k').filterMap point := by
  subst k'
  exact iterations_agree (g:=step D t) (h:=step D u) (step_agree D e) (List.range' i k)

theorem agree (D : Setup S) (e : SameWarp t u) :
    (program D t).filterMap point = (program D u).filterMap point := by
  have main := actions_agree D e 0 (work D t-1) (work D u-1)
    (congrArg (fun n : Nat => n-1) (work_eq D e.2.1))
  have ends := drain_agree D e (work D t-1) (work D u-1)
  have body := both main ends
  have all := both (start_agree D e) body
  exact all

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.agree
