import Kernels.SparseAttention.HangLeast

/-! # Lookup by rank in a different participating lane -/

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t u : Thread k}
   {x : Point} {b : Bar} {n : Nat}

private theorem commute {p : Point → Bool} {xs : List Point} :
    (prior n xs).filter p = prior n (xs.filter p) := by
  simp only [prior,List.filter_filter]
  congr 1
  funext x
  exact Bool.and_comm .. 

theorem warpPartner (mem : x ∈ itinerary H t) (h : x.kind.meets = true)
    (hc : u.1 = t.1) (hw : wp u = wp t) :
    x ∈ itinerary H u ∧ index H u x.rank = index H t x.rank := by
  have he := together hc hw H
  have yes : x ∈ meetings (itinerary H u) := by
    rw [he]
    exact List.mem_filter.mpr ⟨mem,h⟩
  refine ⟨(List.mem_filter.mp yes).1,calls_eq ?_⟩
  exact commute.trans ((congrArg (prior x.rank) he).trans commute.symm)

theorem barPartner (mem : bar n b ∈ itinerary H t) (ht : Named.Member t b)
    (hc : u.1 = t.1) (hu : Named.Member u b) :
    bar n b ∈ itinerary H u ∧ cycle H u n b = cycle H t n b := by
  have he := participate H hc hu ht
  have yes : bar n b ∈ bells b (itinerary H u) := by
    rw [he]
    exact List.mem_filter.mpr ⟨mem,by simp [sees,bar,Kind.bar]⟩
  refine ⟨(List.mem_filter.mp yes).1,congrArg List.length ?_⟩
  exact commute.trans ((congrArg (prior n) he).trans commute.symm)

end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.warpPartner
