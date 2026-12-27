import Kernels.SparseAttention.BankStamp
import Kernels.SparseAttention.SeedIndex
import Kernels.SparseAttention.StartPath

/-! # Every access to an active pipeline word follows entry -/

namespace Lachesis.SparseAttention.Bank
open Front

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {i c o : Nat} {a : MbOp} {r : Rec}

theorem touched (cell : Cell o) (h : Touch r (sm c o)) : ¬History.Quiet r := by
  intro q
  rcases h with ⟨st,hs,x,hx,hl⟩|⟨st,hs,_⟩
  · have e : ∀ l ∈ x.fp, History.Away l := (q.2 st hs (.acc x) hx).1
    exact (e _ hl).2.1 c o rfl (.inl ⟨cell.1,by have := cell.2; omega⟩)
  · rw [q.1] at hs
    contradiction

theorem Clock.later (C : Clock H) (past : H.Past t i) (site : H.AtTick t i a)
    (cell : Cell a.offset) : H.start t ≤ i := by
  by_contra! early
  obtain ⟨r,hr,tag,_⟩ := C.tag site
  have hit := tag.visible
  rcases History.in_place hr past early with h|⟨_,w,_,_,_,eq⟩|⟨m,v,_,_,eq⟩
  · exact touched cell hit h
  · exact tag.old w eq
  · rw [eq] at hit
    simp [Touch,History.barrier,Tree.met,History.launchTail,barEvs,sm] at hit

end Lachesis.SparseAttention.Bank
