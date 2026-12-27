import Kernels.MoeDispatch.Exchange.Prepare
import Kernels.MoeDispatch.Prepare.Trace
import Kernels.MoeDispatch.Stage.Trace

/-! # Obtaining both clock advances from aligned launch paths -/

namespace Lachesis.Dispatch.Exchange
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}

theorem prepares
    (aligned : ∀ t : S.Thread, t.1.val/8%6 = 0 → ∃ P : H.Prefix t (fun _ => True), P.Aligned) :
    Prepares H := by
  intro t j r hr idx u
  unfold launch at idx
  have code : t.1.val/8%6 = 0 := by omega
  obtain ⟨P,pa⟩ := aligned t code
  have tr := Prepare.trace P code
  rw [show t.1.val%8 = r by omega,u] at tr
  exact ⟨P,pa,tr⟩

theorem updates_of_paths (p : Prepares H)
    (aligned : ∀ t : S.Thread, t.1.val/8%6 = 4 → ∃ P : H.Prefix t (fun _ => True), P.Aligned) :
    Updates H := by
  refine updates p ?_
  intro t j r hr idx x u
  unfold launch at idx
  have code : t.1.val/8%6 = 4 := by omega
  obtain ⟨P,pa⟩ := aligned t code
  have tr := Stage.trace P code
  rw [show t.1.val%8 = r by omega,x,u] at tr
  exact ⟨P,_,_,pa,tr⟩

end Lachesis.Dispatch.Exchange
#print axioms Lachesis.Dispatch.Exchange.updates_of_paths
