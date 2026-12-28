import Kernels.FA4SplitContext.CorrPositions

/-! # Position of each issued record and the two barrier-one arrivals -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
open Dispatch (Location)
variable {S : Launches} {t : S.Thread} {p f : Launched} {c : FA4SplitContext.Call}
  {B : Block c} {k : KLaunch} {A : Nat → Nat → Factors} {F : Nat → Final}
  {z : Nat → Packed} {x : Entry Location}

theorem standby_active (warp : t.2.2.val/128=2) (hx : x ∈ standby c p f t) : x.Active :=
  (standby_free warp hx).active

namespace Block

theorem Site.clear (h : B.Site k t F z x) : x.Active ∧ NoMarker x := by
  cases h with
  | pad =>
    constructor <;> rintro _ _ ⟨_,_,rfl⟩ <;> simp
  | part =>
    constructor <;> rintro _ _ rfl <;> simp
  | logs =>
    constructor <;> rintro _ _ ⟨_,_,rfl⟩ <;> simp

theorem trace_active (warp : t.2.2.val/128=2) (hx : x ∈ B.trace p f t A F z) : x.Active := by
  rcases List.mem_append.mp hx with early|rest
  · exact (startup_free warp early).active
  rcases store_shape rest with other|⟨_,_,rfl⟩|site
  · exact other.active
  · exact .named
  exact site.clear.1

theorem marker_position {q : Nat} (warp : t.2.2.val/128=2)
    (hx : (B.trace p f t A F z)[q]? = some x) (occurs : ¬NoMarker x) :
    ∃ m<2, x = marker t m ∧ ∃ j, q = (B.earlyActions p f t A).length+j ∧
      (B.ending p f t F z)[j]? = some x := by
  have mem := List.mem_of_getElem? hx
  rw [trace,List.mem_append] at mem
  have tail := mem.resolve_left (fun h => occurs (startup_free warp h).other)
  rcases store_shape tail with other|⟨m,small,rfl⟩|site
  · exact (occurs other.other).elim
  · refine ⟨_,small,rfl,?_⟩
    rw [separate] at hx
    by_cases early : q < (B.earlyActions p f t A).length
    · rw [List.getElem?_append_left early] at hx
      exact (occurs (early_free warp (List.mem_of_getElem? hx)).other).elim
    rw [List.getElem?_append_right (le_of_not_gt early)] at hx
    exact ⟨_,by omega,hx⟩
  exact (occurs site.clear.2).elim

end Block
end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.marker_position
