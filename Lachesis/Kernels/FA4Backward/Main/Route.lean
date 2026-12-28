import Kernels.FA4Backward.Main.Roles
import Kernels.FA4Backward.Main.ComputeAgree
import Kernels.FA4Backward.Main.Reduce
import Kernels.FA4Backward.Main.LoadAgree
import Kernels.FA4Backward.Main.HandleFront

/-! # One sequence of collective offers in every physical warp -/

namespace Lachesis.Backward.Main
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

private theorem role_agree (D : Setup S) (e : SameWarp t u) :
    (role D t).filterMap point = (role D u).filterMap point := by
  simp only [role,e.2.2]
  split
  · exact Reduce.agree D e
  split
  · exact Compute.agree D e
  split
  · exact Issuer.agree D e
  split
  · rw [List.filterMap_append,List.filterMap_append,Load.agree D e]
  split
  · rw [List.filterMap_append,List.filterMap_append,Relay.agree D e]
  rfl

theorem agree (D : Setup S) (e : SameWarp t u) :
    route (actions D) t = route (actions D) u := by
  have same : tid t/128 = tid u/128 := by
    have eq := e.2.2
    unfold warp at eq
    omega
  simp only [route,actions,List.filterMap_append,prologue_agree D e,List.filterMap_cons,
    firstAction,together,point,same,role_agree D e]

theorem issuer_front (D : Setup S) (hw : warp t = 12) :
    ∃ g, actions D t = Handle.front D t ++ .handle :: g := by
  refine ⟨Issuer.leg D t ++
    Issuer.close t ++ [fixed exitRecord],?_⟩
  rw [issuer_path D hw]
  simp only [Handle.front,Handle.granted,Issuer.program,Issuer.start,List.append_assoc,
    List.cons_append,List.nil_append]

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.agree
