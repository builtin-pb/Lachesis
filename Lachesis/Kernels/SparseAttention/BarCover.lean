import Kernels.SparseAttention.Post
import Kernels.SparseAttention.SeedIndex
import Kernels.SparseAttention.NamedRules

/-! # Every access to barrier zero comes from PC 125 -/

namespace Lachesis.SparseAttention.History
open Front Warp Shield

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {i j m n p q : Nat} {r : Rec} {u : Told}

def NoBar (r : Rec) : Prop :=
  (∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → ∀ c, Loc.bar c 0 ∉ a.fp) ∧
  (∀ st ∈ r.unit, ∀ a ∈ st, ∀ c, Loc.bar c 0 ∉ a.fp)

theorem no_bar_letter (h : Letter t n p r m q) : NoBar r := by
  cases h
  case other clear _ =>
    exact ⟨fun st hs a ha c hc => (clear.own st hs a ha _ hc).2 c rfl,
      fun st hs a ha c hc => (clear.unit st hs a ha _ hc).1 c 0 rfl⟩
  all_goals simp [NoBar,waitRec,arriveRec,askRec,toldRec,fenceRec,Access.signal,mb,smBytesAt,sm]

theorem no_bar_post {rs : List Rec} (h : Letters t n p rs) (hr : r ∈ rs) : NoBar r := by
  induction h with
  | nil => cases hr
  | cons first _ ih =>
    rcases List.mem_cons.mp hr with rfl|hr
    · exact no_bar_letter first
    · exact ih hr

theorem at_front (past : H.Past t i) (hr : (H.runs t)[i]? = some r) :
    NoBar r ∨ ∃ m u, 2 ≤ m ∧ r = barrier t m u := by
  rcases lt_or_ge i (H.start t) with early|late
  · rcases in_place hr past early with h|⟨_,w,_,_,_,rfl⟩|⟨m,u,hm,_,rfl⟩
    · exact .inl ⟨fun _ hs _ ha => h.no_bar hs ha,by rw [h.1]; simp⟩
    · exact .inl (by simp [NoBar,fresh,mb,smBytesAt,sm])
    · exact .inr ⟨_,_,hm,rfl⟩
  refine .inl (no_bar_post (post past late) (List.mem_of_getElem? (i := i-H.start t) ?_))
  rw [List.getElem?_drop,Nat.add_sub_of_le late,List.getElem?_take]
  simpa using hr

end Lachesis.SparseAttention.History
