import Kernels.AllReduce.SharedCells
import Kernels.MoeDispatch.History

/-! # Reading a shared scalar after the writer's barrier -/

namespace Lachesis.Dispatch.History
open Front Exec

variable {S : Launches} {C : Calls} (H : History S C)

theorem shared_value {w e : H.E} {v c off n : Nat} {name : String} {κ : Fin S.launches.length}
    (fp : H.X.fp e = AllReduce.sharedBytes κ.val c name off n)
    (same : H.X.fp w = H.X.fp e) (read : H.X.Reads e) (ro : ¬H.X.Writes e)
    (write : H.X.Writes w) (ni : ¬H.X.IsInit w)
    (val : H.X.wv w = .num v) (lt : v < 2^(8*n)) (before : H.X.Cause w e)
    (only : ∀ l ∈ H.X.fp e, ∀ f, ¬H.X.IsInit f → H.X.Writes f → H.X.In f l → f=w) :
    H.X.rv e = .num v := by
  refine Eq.trans (H.ok.rv_eq read ?_ same (.inr ⟨v,8,val,?_,?_⟩)) val
  · intro l hl
    obtain ⟨b,rf⟩ := H.ok.wf.rf_total _ _ read hl
    obtain ⟨hw,_,hb,_⟩ := H.ok.wf.rf_wf _ _ _ rf
    by_cases init : H.X.IsInit b
    · have hit : H.X.In w l := by rw [In,same]; exact hl
      exact (H.ok.no_read_init rf init write hit ni (by rintro rfl; exact ro write) before).elim
    rw [only l hl b init hw hb] at rf
    exact rf
  · intro l hl
    rw [fp] at hl
    obtain ⟨b,_,rfl⟩ := AllReduce.sharedBytes.mem.mp hl
    rw [H.graph.space]
    simp only [Launches.prog,Option.bind_some,List.getElem?_eq_getElem κ.isLt,Option.elim_some]
    rfl
  · simpa only [fp,AllReduce.sharedBytes,List.length_map,List.length_range] using lt

end Lachesis.Dispatch.History
#print axioms Lachesis.Dispatch.History.shared_value
