import Kernels.DeepSeekRouter.Boundary
import Kernels.DeepSeekRouter.Cluster.Load

/-! # Both replies of a vector argument read at a suspension -/

namespace Lachesis.Router.History
open Front Exec

variable {g : Gate} {S : Launches} {a b : Launched} {H : History g S a b} {t : S.Thread}

theorem param_pair_load {i : Nat} {r : Record} (hr : (H.runs t)[i]? = some r)
    (seen : H.Seen t i 0) : PairSupplied (S := S) t.1 r := by
  rintro j p o n v w h _ rfl
  obtain ⟨e,he⟩ := seen (j := 0)
    (z := .acc ⟨paramBytes (S := S) t.1 p o n,.read .weak .ret v⟩) trivial
    (by rw [ownAt,hr]; rfl)
  obtain ⟨f,hf⟩ := seen (j := 1)
    (z := .acc ⟨paramBytes (S := S) t.1 p (o+n) n,.read .weak .ret w⟩) trivial
    (by rw [ownAt,hr]; rfl)
  exact ⟨H.param_load h he,H.param_load h hf⟩

end Lachesis.Router.History
