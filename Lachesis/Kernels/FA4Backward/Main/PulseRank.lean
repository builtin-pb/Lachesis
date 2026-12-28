import Kernels.FA4Backward.Main.PulseCompute
import Kernels.FA4Backward.Main.PulseRelay

/-! # Compute warps post three kinds of credit

The last +96 falls in the epilogue, beyond the repeated intervals.
All earlier +96 sends fall after the next S loads. -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {a e q : H.E} {w : Word} {i j n m c p k r : Nat}

open Main.Compute

def rankSeat (t : S.Thread) := 8*(block t%2)+(warp t-4)

theorem rank_lt (hw : 4 ≤ warp t ∧ warp t < 12) : rankSeat t < 16 := by
  unfold rankSeat; omega

theorem rank_seat (h : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12)
    (el : lane t = leader D t) (port : p = 72 ∨ p = 88 ∨ p = 96) :
    Seat D t p (base (block t)) (rankSeat t) := by
  rcases port with rfl|rfl|rfl
  all_goals
    refine ⟨h,by decide,rank_lt hw,fun _ => by unfold base; omega,?_,?_,el⟩
    · change block t = base (block t)+rankSeat t/8
      unfold base rankSeat; omega
    · change warp t = 4+rankSeat t%8
      unfold rankSeat; omega

theorem readyP (h : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12)
    (hi : i < work D t) (el : lane t = leader D t) :
    Ticket D t 72 (base (block t)) i (rankSeat t) := by
  refine ⟨⟨rank_seat h hw el (.inl rfl),hi,
    fun e => False.elim (by revert e; decide),?_⟩,?_⟩
  · intro _ _
    change Pulse.send D t 72 i (rankSeat t) < (Compute.iteration D t i).length
    simp only [Pulse.send,Compute.iteration,probabilities,notify,signalPair,picked,gate,el,
      ↓reduceIte,List.length_append,List.length_cons,List.length_nil]
    omega
  apply (s_test hw hi).checked (by decide)
  change (statBook D t).baseAt i + 1 < (statBook D t).baseAt i + Pulse.send D t 72 i (rankSeat t)
  simp only [Pulse.send,a1723,List.length_append,List.length_cons,List.length_nil]
  omega

theorem readyDS (h : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12)
    (hi : i < work D t) (el : lane t = leader D t) :
    Ticket D t 88 (base (block t)) i (rankSeat t) := by
  refine ⟨⟨rank_seat h hw el (.inr (.inl rfl)),hi,
    fun e => False.elim (by revert e; decide),?_⟩,?_⟩
  · intro _ _
    change Pulse.send D t 88 i (rankSeat t) < (Compute.iteration D t i).length
    simp only [Pulse.send,Compute.iteration,returned,signalPair,picked,gate,el,↓reduceIte,
      List.length_append,List.length_cons,List.length_nil]
    omega
  apply (dp_test hw hi).checked (by decide)
  change (statBook D t).baseAt i + ((probabilities D t i).length+1) <
    (statBook D t).baseAt i + Pulse.send D t 88 i (rankSeat t)
  simp only [Pulse.send,a2697,List.length_append,List.length_cons,List.length_nil]
  omega

theorem staged (h : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12)
    (hi : i < work D t) (el : lane t = leader D t) :
    Ticket D t 96 (base (block t)) i (rankSeat t) := by
  refine ⟨⟨rank_seat h hw el (.inr (.inr rfl)),hi,
    fun e => False.elim (by revert e; decide),?_⟩,?_⟩
  · intro _ lt
    change Pulse.send D t 96 i (rankSeat t) < (Compute.iteration D t (i+1)).length
    simp only [Pulse.send,lt,Compute.iteration,probabilities,a1723,a1735,a1769,prior,picked,
      gate,ite_eq_left (Nat.succ_ne_zero i),el,↓reduceIte,List.length_append,List.length_cons,List.length_nil]
    omega
  apply (ds_test hw hi).checked (by decide)
  have bound := (List.getElem?_eq_some_iff.mp (ds_poll D t i)).1
  exact lt_of_lt_of_le (Book.apart (statBook D t) (Nat.lt_succ_self i) bound)
    (Nat.le_add_right _ (Pulse.send D t 96 i (rankSeat t)))

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.staged
