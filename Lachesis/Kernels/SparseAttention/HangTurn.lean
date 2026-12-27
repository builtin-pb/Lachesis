import Kernels.SparseAttention.HangBells
import Kernels.SparseAttention.NamedClock

/-! # The count of named arrivals advances only at their checkpoints -/

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {m i : Nat} {r : Rec} {b : Bar} {pt : Option Point}

private theorem short (hr : (H.runs t)[i]? = some r) (h : r.own.length ≤ 3) :
    Named.turn (H.runs t) t.1 b (i+1) = Named.turn (H.runs t) t.1 b i := by
  refine Named.no_turn hr ?_
  intro u v mark
  have tail := mark.2
  rw [List.getElem?_eq_none h] at tail
  contradiction

theorem Emission.turn (hr : (H.runs t)[i]? = some r)
    (h : Emission t m r (pt.map Point.kind)) :
    Named.turn (H.runs t) t.1 b (i+1) =
      Named.turn (H.runs t) t.1 b i + (bells b pt.toList).length := by
  cases pt with
  | none => exact short hr h.1
  | some pt =>
    rcases pt with ⟨n,kind⟩
    cases kind with
    | warp => exact short hr h.short
    | tick op =>
      cases op with
      | arrive => exact short hr h.1
      | wait =>
        obtain ⟨_,_,rfl⟩ := h
        exact short hr (by simp [Shield.waitRec])
    | reserve =>
      obtain ⟨u,v,rfl⟩ := h
      refine Named.no_turn hr ?_
      intro a y mark
      have arrival := mark.1
      by_cases h : ln t = 0 <;> simp [Tree.allocTail,Tree.met,h,Named.arrival] at arrival
    | named c =>
      obtain ⟨pc,u,rfl⟩ := h
      by_cases he : c = b
      · subst c
        simp [bells,sees,Kind.bar]
        exact Named.turn_succ hr (u := u.own 2) (v := u.own 3) ⟨rfl,rfl⟩
      · simp [bells,sees,Kind.bar,he]
        exact Named.no_turn hr (Named.other he)

theorem calls_one (pt : Option Point) :
    calls pt.toList = ((pt.map Point.kind).any Kind.meets).toNat := by
  cases pt with
  | none => rfl
  | some z => rcases z with ⟨_,kind⟩; cases kind <;> rfl

end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.Emission.turn
