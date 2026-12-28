import Kernels.FA4Backward.Main.ForwardPages
import Kernels.FA4Backward.Main.PulseRelay
import Kernels.FA4Backward.Main.ForwardPulse
import Kernels.FA4Backward.Main.ForwardRange

/-! # Prefix comparison in two peer intervals

For a lower bound, an index need not even be within its interval.
Use the shorter of the indicated prefix and the whole interval. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 12288
set_option maxHeartbeats 1150000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {i j k d : Nat}
  {B C : Book}

theorem across (left : B.Exact (Main.actions D t)) (right : C.Exact (Main.actions D u))
    (lo : i < B.count) (hi : i < C.count)
    (eq : ((B.pre ++ B.page i).filterMap point).length =
      ((C.pre ++ C.page i).filterMap point).length)
    (lim : j ≤ (B.turn i).length)
    (step : meter (B.turn i) j < meter (C.turn i) k)
    (last : C.baseAt i+k ≤ d) :
    slot D t (B.baseAt i+j) < slot D u d := by
  have shrunk : meter (C.turn i) (min k (C.turn i).length) = meter (C.turn i) k := by
    rcases le_total k (C.turn i).length with h|h
    · rw [min_eq_left h]
    unfold meter
    rw [min_eq_right h,List.take_length,List.take_of_length_le h]
  apply lt_of_lt_of_le _ (slot_mono (le_trans
    (Nat.add_le_add_left (min_le_left k (C.turn i).length) _) last))
  rw [page D t left lo lim,page D u right hi (min_le_right _ _),shrunk,eq]
  exact Nat.add_lt_add_left step _

open private Reduce.initial_agree Reduce.cycles from Kernels.FA4Backward.Main.Reduce in
theorem reduce_edge (D : Setup S) (sw : SameWarp t u)
    (hw : warp t < 4) (hi : i < work D t) (k : Nat) :
    slot D t ((Pulse.reduceBook D t).baseAt i) <
      slot D u (Pulse.sendAt D u 152 i k) := by
  have wu : warp u < 4 := sw.2.2 ▸ hw
  have iu : i < work D u := by rw [← work_eq D sw.2.1]; exact hi
  refine across (i:=i) (j:=0) (k:=3) (Pulse.reduce_exact D hw) (Pulse.reduce_exact D wu)
    hi iu ?_ (Nat.zero_le _) (Nat.zero_lt_one) ?_
  · have eq := Reduce.cycles D sw i i rfl
    change ((lead D t ++ Reduce.start t ++ Reduce.iterations D t 0 i).filterMap point).length =
      ((lead D u ++ Reduce.start u ++ Reduce.iterations D u 0 i).filterMap point).length
    simp only [List.filterMap_append,eq,lead_meter D sw,Reduce.initial_agree sw]
  change _+3 ≤ (Pulse.reduceBook D u).baseAt i + 10
  exact Nat.add_le_add_left (by decide) _

theorem relay_meter (D : Setup S) (sw : SameWarp t u) (i : Nat) :
    (((Pulse.relayBook D t).pre ++ (Pulse.relayBook D t).page i).filterMap point).length =
      (((Pulse.relayBook D u).pre ++ (Pulse.relayBook D u).page i).filterMap point).length := by
  have eq := Reduce.list_agree (f:=Relay.step D t) (g:=Relay.step D u) (fun n => by
    simp only [Relay.step,picked,gate_points,List.filterMap_cons,List.filterMap_nil,
      List.filterMap_append,work_eq D sw.2.1]
    simp only [Relay.notifyPeer,Relay.giveBack,Relay.giveLocal,fixed,Act.poll,
      Act.signal,point,elect,together,ite_self]) (List.range' 0 i)
  simp only [Pulse.relayBook,Book.page,List.filterMap_append,lead_meter D sw,eq]

theorem relay_edge (D : Setup S) (sw : SameWarp t u)
    (hw : warp t = 14) (hi : i+1 < work D t) :
    slot D t ((Pulse.relayBook D t).baseAt i) <
      slot D u (Pulse.sendAt D u 104 i 0) := by
  have wu : warp u = 14 := sw.2.2.symm.trans hw
  have iu : i < work D u := by rw [← work_eq D sw.2.1]; omega
  refine across (i:=i) (j:=0) (k:=2) (Pulse.relay_exact D hw) (Pulse.relay_exact D wu)
    (show i < work D t by omega) iu (relay_meter D sw i) (Nat.zero_le _) Nat.zero_lt_one ?_
  exact Nat.add_le_add_left (by decide : 2 ≤ 9) _

theorem home_edge (D : Setup S) (sw : SameWarp t u)
    (hw : warp t = 14) (hi : i+1 < work D t) (el : lane u = leader D u) :
    slot D t (Pulse.at336 D t (i+1)) < slot D u (Pulse.sendAt D u 104 i 0) := by
  have wu : warp u = 14 := sw.2.2.symm.trans hw
  have iu : i+1 < work D u := by rw [← work_eq D sw.2.1]; exact hi
  refine across (i:=i) (j:=Pulse.slot336 D t i) (k:=9)
    (Pulse.relay_exact D hw) (Pulse.relay_exact D wu)
    (show i < work D t by omega) (show i < work D u by omega)
    (relay_meter D sw i) ?_ ?_ le_rfl
  · simp only [Pulse.relayBook,Pulse.slot336,Relay.step,List.length_cons,List.length_append]
    omega
  by_cases et : lane t = leader D t <;>
    simp only [Pulse.relayBook,Pulse.slot336,Relay.step,picked,gate,el,et,hi,iu,↓reduceIte] <;>
    exact Nat.lt_succ_self _

theorem stat_across (sw : SameWarp t u) (hw : 4 ≤ warp t ∧ warp t < 12)
    (hi : i < work D t)
    (lim : j ≤ (Compute.iteration D t i).length)
    (step : meter (Compute.iteration D t i) j < meter (Compute.iteration D u i) k)
    (last : (statBook D u).baseAt i+k ≤ d) :
    slot D t ((statBook D t).baseAt i+j) < slot D u d := by
  have wu : 4 ≤ warp u ∧ warp u < 12 := by rw [← sw.2.2]; exact hw
  have iu : i < work D u := by rw [← work_eq D sw.2.1]; exact hi
  exact across (i:=i) (j:=j) (k:=k) (stat_exact D hw) (stat_exact D wu)
    hi iu (base_meter D sw .dot false i) lim step last

theorem mma_across (sw : SameWarp t u) (hw : Pulse.issuing t)
    (hi : i ≤ work D t)
    (lim : j ≤ ((mmaBook D t).turn i).length)
    (step : meter ((mmaBook D t).turn i) j < meter ((mmaBook D u).turn i) k)
    (last : (mmaBook D u).baseAt i+k ≤ d) :
    slot D t ((mmaBook D t).baseAt i+j) < slot D u d := by
  have wu : Pulse.issuing u := by unfold Pulse.issuing; rw [← sw.2.2,← sw.2.1]; exact hw
  have iu : i ≤ work D u := by rw [← work_eq D sw.2.1]; exact hi
  exact across (i:=i) (j:=j) (k:=k) (mma_exact D hw.1 hw.2) (mma_exact D wu.1 wu.2)
    (show i < work D t-1+2 by omega) (show i < work D u-1+2 by omega)
    (by simpa only [Load.Feed.book,Load.Feed.localWord,hw.2,wu.2,Bool.false_eq_true,
      ↓reduceIte] using base_meter D sw .q false i) lim step last

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.reduce_edge
#print axioms Lachesis.Backward.Main.Forward.relay_edge
