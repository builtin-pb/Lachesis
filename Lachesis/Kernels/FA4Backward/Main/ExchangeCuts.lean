import Kernels.FA4Backward.Main.ExchangeEvents
import Kernels.FA4Backward.Main.LoadReadUsePoll
import Kernels.FA4Backward.Main.ComputeValuePhases

/-! # The two proxy fences enclosing the dS writes -/

namespace Lachesis.Backward.Main.Exchange
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}

variable {r' : Record} {st : List (Lachesis.Access Place Nat .unit)}
  {b : Lachesis.Access Place Nat .unit} {z' : Loc}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host

open FA4Causal (spot)
open Load
variable {g s h : Nat} {act : Act} {v' : Val} {rec : Record}

open Load.Feed (prior_get follow_get)
open Compute (stage3 untilGate lowActs highActs probabilities a2505 a2654 a2375 a2392 a2500 a2544 a2652 reuse)

theorem size_low (t : S.Thread) (i : Nat) :
    (lowActs t i).length = 17 := rfl

theorem size_high (t : S.Thread) (i : Nat) :
    (highActs t i).length = 14 + (a2505 t).length + (a2654 t).length := by
  rw [highActs,List.length_append,List.length_append]
  rfl

theorem bracket (D : Setup S) (t : S.Thread) (i : Nat) (hg : g < 2) (hk : k < 4) :
    Pulse.dsAt D t i + 1 < putAt D t i g k ∧
      putAt D t i g k < stage3 D t i 4 := by
  have first : Pulse.dsIndex D t i = (probabilities D t i).length+29 := by
    rw [Pulse.dsIndex,List.length_append]
    rfl
  have four (p : Nat) : (Compute.writes t p).length = 4 := rfl
  simp only [Pulse.dsAt,first,putAt,start,Compute.Transfer.dStart,stage3,untilGate,List.length_append,
    four,List.length_cons,List.length_nil,size_low,size_high,a2505,a2654,gate]
  split_ifs <;> simp only [four,List.length_nil] <;> omega

theorem inspect (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) :
    (actions D t)[Pulse.dsAt D t i+1]? = some (fixed Compute.proxy) := by
  rw [Pulse.dsAt,add_assoc]
  apply (stat_exact D hw).get (show i < (statBook D t).count from hi)
  change (Compute.iteration D t i)[Pulse.dsIndex D t i+1]? = _
  unfold Compute.iteration
  iterate 3 apply prior_get
  rw [Pulse.dsIndex,add_assoc]
  apply follow_get
  rfl

theorem after_three (D : Setup S) (t : S.Thread) (i : Nat) :
    stage3 D t i 4 < Pulse.sendAt D t 344 i 2 := by
  change (statBook D t).baseAt i + (untilGate D t i 4).length <
    (statBook D t).baseAt i + Pulse.send D t 344 i 2
  simp only [untilGate,Pulse.send,List.length_append,List.length_cons,List.length_nil]
  unfold Compute.a2735
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

theorem issued (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) (tx : tid t%256 = 0) :
    (actions D t)[Pulse.sendAt D t 344 i 2]? = some (Compute.copy t) := by
  change (actions D t)[(statBook D t).baseAt i+Pulse.send D t 344 i 2]? = _
  apply (stat_exact D hw).get (show i < (statBook D t).count from hi)
  change (Compute.iteration D t i)[Pulse.send D t 344 i 2]? = _
  unfold Compute.iteration Compute.send
  rw [← List.append_assoc]
  apply follow_get
  simp [Compute.a2740,gate,tx,Compute.a2743]

theorem piece_get (t : S.Thread) (p : Nat) (hk : k < 4) :
    (Compute.writes t p)[k]? = some (.store4 t (Compute.offset t p k)) := by
  rw [List.getElem?_eq_getElem (show k < (Compute.writes t p).length from hk)]
  simp [Compute.writes]

theorem store_at (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t)
    (hg : g < 2) (hk : k < 4) :
    (actions D t)[putAt D t i g k]? = some (.store4 t (address t g k)) := by
  apply (stat_exact D hw).get (show i < (statBook D t).count from hi)
  change (Compute.iteration D t i)[start D t i g+k]? = _
  unfold Compute.iteration address origin start
  by_cases own : g = block t%2
  · rw [ite_eq_left own,ite_eq_left own]
    iterate 3 apply prior_get
    rw [← List.length_append,add_assoc _ 14 k]
    apply follow_get
    unfold highActs
    rcases (show g=0 ∨ g=1 by omega) with rfl|rfl
    · have low : block t%2 ≠ 1 := by omega
      apply prior_get
      exact follow_get (show (a2505 t)[k]? = _ by
        rw [a2505,gate,ite_eq_left low]; exact piece_get _ _ hk)
    have high : block t%2 ≠ 0 := by omega
    have none : a2505 t = [] := by rw [a2505,gate,ite_eq_right (by omega)]
    rw [none,List.append_nil]
    exact follow_get (show (a2654 t)[k]? = _ by
      rw [a2654,gate,ite_eq_left high]; exact piece_get _ _ hk)
  rw [ite_eq_right own,ite_eq_right own]
  apply prior_get
  rw [← List.length_append,← List.length_append,← List.length_append]
  exact follow_get (piece_get _ _ hk)

end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.store_at
#print axioms Lachesis.Backward.Main.Exchange.bracket
