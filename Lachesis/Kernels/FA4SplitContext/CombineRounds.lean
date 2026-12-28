import Kernels.FA4SplitContext.CombineSeries
import Kernels.FA4SplitContext.CombineSupplied

/-! # No visible reply can disagree during the three butterflies -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
open Dispatch (Location)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k n l m b pc : Nat} {z : State}

structure Synced (P : Lane H t b z) (i : Nat) : Prop where
  checked : Checked P (firstBar t c p a b + 2 + i)
  past : Past P (firstBar t c p a b + 2 + i) (scanCount b + 1 + i)
  count : meetings ((trace t c p a b (expected H t b)).take (firstBar t c p a b+2+i)) =
    scanCount b + 1 + i

theorem more {es : List (Entry Location)} {x} (hx : es[j]? = some x) :
    meetings (es.take (j+1)) = meetings (es.take j) + x.meets := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hx
  rw [List.take_succ_eq_append_getElem lt,meeting_append]
  simp [meetings]

theorem synced_start (F : Frame H) (G : Supply H) (U : H.Units) (A : Active c t b)
    (P : Lane H t b z) : Synced P 0 := by
  refine ⟨reduction_checked F G U A P,?_,?_⟩
  · intro i j pt lt k d q o ins hit
    rcases (Nat.lt_succ_iff.mp lt).eq_or_lt with rfl|early
    · obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨_,rfl⟩ := pt.shape read_index hr
      cases k <;> cases d <;> simp at hit
    exact (first_seat A P F G).past_next pt early hit
  · change meetings ((trace t c p a b (expected H t b)).take (firstBar t c p a b + 1 + 1)) = _
    rw [more read_index,more first_index,first_number A H]
    rfl

theorem synced (F : Frame H) (G : Supply H) (U : H.Units) (b : Nat) (hi : i ≤ 15) :
    ∀ (t : S.Thread) (z : State), Active c t b → ∀ P : Lane H t b z, Synced P i := by
  induction i with
  | zero => exact fun _ _ => synced_start F G U
  | succ i ih =>
    intro t z A P
    obtain ⟨pc,values,plan⟩ := at_round H t b i hi
    obtain ⟨x,hx,here⟩ := plan t rfl rfl
    obtain ⟨ready,past,count⟩ := ih (by omega) t z A P
    have seat := here.seat A.third hx count ready past
    refine ⟨here.advance F A.third hx seat ?_,seat.past_next,?_⟩
    · intro u same sameX warp j k d o ins hit seen
      have B := A.peer same sameX
      obtain ⟨z',⟨Q⟩⟩ := lane H B
      obtain ⟨y,hy,g⟩ := plan u sameX warp
      obtain ⟨good,sm,ct⟩ := ih (by omega) u z' B Q
      have loc : (S.prog.env t).meet full (scanCount b + 1 + i) =
          (S.prog.env u).meet full (scanCount b + 1 + i) := by
        rw [History.meet,History.meet,same,sameX,warp]
      rw [loc] at hit
      exact (g.seat B.third hy ct good sm).identify hit seen
    change meetings ((trace t c p a b (expected H t b)).take (firstBar t c p a b + 2 + i + 1)) = _
    rw [more hx,count]
    cases here <;> rfl

end Lachesis.FA4SplitContext.Combine
