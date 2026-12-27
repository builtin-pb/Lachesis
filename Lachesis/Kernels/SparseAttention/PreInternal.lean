import Kernels.SparseAttention.Catalogue
import Kernels.SparseAttention.ShieldGlobal

/-! # No output writer before CTA barrier zero -/

namespace Lachesis.SparseAttention.History
open Front

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d} {i : Nat} {r : Rec}

theorem pre_internal (past : H.Past t i) (early : i < H.start t) (hr : (H.runs t)[i]? = some r) :
    Shield.Internal r := by
  rcases in_place hr past early with h|⟨_,_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩
  · refine ⟨fun st hs a ha _ l hl => ?_,by rw [h.1]; simp⟩
    exact ((h.2 st hs (.acc a) ha).1 l hl).2.2
  · exact ⟨by simp [fresh,mb,smBytesAt,sm],by simp [fresh]⟩
  · exact ⟨by simp [barrier,Tree.met,launchTail,barEvs],by simp [barrier]⟩

end Lachesis.SparseAttention.History
