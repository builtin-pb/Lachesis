import Kernels.FA4SplitContext.StreamFed
import Kernels.FA4SplitContext.StreamReturned
import Kernels.FA4SplitContext.MapReady

/-! # The caller's theorem from launch safety -/
namespace Lachesis.FA4SplitContext
open Front

theorem results_of_claim (proved : LaunchesClaim texts Contract) : Results texts := by
  intro ds dec S call admits runs issued E X full ok c p f a grids host
  rw [decoded] at dec
  cases dec
  obtain ⟨_,dec',_,_,launch⟩ := proved
  rw [decoded] at dec'
  cases dec'
  have safe := (launch S admits call).1
  obtain ⟨_,p',f',a',grids',ds,_⟩ := call
  obtain ⟨rfl,rfl,rfl⟩ : p' = p ∧ f' = f ∧ a' = a := by simpa using grids'.symm.trans grids
  let H := History.of host grids ds admits issued full ok
  have V := Verification.of_election full (H.accepts_meetings full safe).1
  exact ⟨c.count,V.handoff,H.returned full safe V.handoff⟩

end Lachesis.FA4SplitContext
#print axioms Lachesis.FA4SplitContext.results_of_claim
