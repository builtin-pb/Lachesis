import Kernels.FA4Backward.Main.TrafficPayload
import Kernels.FA4Backward.Main.PulseExchange
import Kernels.FA4Backward.Main.ComputeValueTrace

/-! # Sites of the two dS spills and the peer transfer

Both ranks write the local operand at the same place, after both
transfers and the credit. Index the outgoing spill independently of
the half being transmitted. -/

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

open Compute
open Main.Traffic (Section)

def start (D : Setup S) (t : S.Thread) (i g : Nat) :=
  if g = block t%2 then
    (probabilities D t i).length+(lowActs t i).length+14
  else (probabilities D t i).length+(lowActs t i).length+(highActs t i).length+
    (Compute.returned D t).length

def origin (t : S.Thread) (g : Nat) :=
  if g = block t%2 then 181248+16384*g else 132096

inductive EventAt (D : Setup S) (t : S.Thread) (i : Nat) : Nat → Act → Prop where
  | stat {dot : Bool} {g k j : Nat} : EventAt D t i j (Compute.Stats.action t dot g k)
  | spill {g k : Nat} (hg : g < 2) (hk : k < 4) :
      EventAt D t i (start D t i g+k) (.store4 t (Compute.offset t (origin t g) k))
  | bulk (tx : tid t%256 = 0) :
      EventAt D t i (Pulse.send D t 344 i 2) (Compute.copy t)

def SegmentAt (D : Setup S) (t : S.Thread) (i n : Nat) (f : List Act) :=
  ∀ ⦃j a⦄, f[j]? = some a → Section t (EventAt D t i (n+j)) a

namespace SegmentAt

variable {xs ys : List Act}

theorem join (hl : SegmentAt D t i n xs) (hr : SegmentAt D t i (n+xs.length) ys) :
    SegmentAt D t i n (xs++ys) := by
  intro j a e
  by_cases lt : j < xs.length
  · rw [List.getElem?_append_left lt] at e
    exact hl e
  rw [List.getElem?_append_right (by omega)] at e
  rw [show n+j = n+xs.length+(j-xs.length) by omega]
  exact hr e

theorem quiet (h : ∀ j a, a ∈ xs → Section t (EventAt D t i j) a) :
    SegmentAt D t i n xs := fun {_ _} e => h _ _ (List.mem_of_getElem? e)

theorem chunks {b : Bool} :
    ∀ a ∈ Stats.actions t b g, Section t (EventAt D t i j) a := by
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact .access .stat

theorem put (hg : g < 2) (eq : n = start D t i g) (loc : p = origin t g) :
    SegmentAt D t i n (Compute.writes t p) := by
  subst n p
  intro j a hit
  have hj := List.getElem?_eq_some_iff.mp hit
  obtain ⟨lt,rfl⟩ := hj
  simp only [Compute.writes,List.length_map,List.length_range] at lt
  simp only [Compute.writes,List.getElem_map,List.getElem_range]
  exact .access (.spill hg lt)

theorem exchange :
    SegmentAt D t i (Compute.probabilities D t i ++ lowActs t i ++ highActs t i ++
      Compute.returned D t ++ Compute.writes t 132096 ++ a2735 t).length (a2740 t) := by
  intro j a hit
  unfold a2740 gate at hit
  split at hit
  · rename_i tx
    rcases j with _|_|_|_|j <;> simp [a2743] at hit
    · subst a; exact .fence
    · subst a; exact .signal (by decide)
    · subst a; exact .signal (by decide)
    subst a
    exact .access (.bulk tx)
  simp at hit

theorem before_stores :
    SegmentAt D t i n (probabilities D t i ++ lowActs t i ++ (a2544 t ++ Stats.actions t true 1 ++
      a2652 t ++ reuse t i)) := by
  apply quiet
  intro j
  unfold probabilities a1723 a1735 a1769 prior post96 probActs notify a2358 signalPair releaseRow
    lowActs a2375 a2392 a2500 a2544 a2652 reuse
  repeat' first
    | refine Section.append ?_ ?_
    | exact chunks
    | refine Section.chosen ?_
    | refine Section.optional ?_
    | refine Section.cons ?_ ?_
    | exact Section.bar
    | exact Section.tcLoad
    | exact Section.tcStore
    | exact Section.tcWait
    | exact Section.fence
    | exact Section.warpBarrier
    | exact Section.poll (by decide)
    | exact Section.signal (by decide)
    | simp only [List.not_mem_nil, false_implies, implies_true]

theorem through_high :
    SegmentAt D t i 0 (probabilities D t i ++ lowActs t i ++ highActs t i) := by
  have len : (a2544 t ++ Stats.actions t true 1 ++ a2652 t ++ reuse t i).length = 14 := rfl
  unfold highActs
  rw [← List.append_assoc,← List.append_assoc]
  refine join (join before_stores ?_) ?_
  · unfold a2505 gate
    split
    · rename_i yes
      have zero : block t%2 = 0 := by omega
      apply put (g:=0) (by decide)
      · rw [List.length_append,len]
        simp [start,zero]
      simp [origin,zero]
    intro j a h; simp at h
  unfold a2654 gate
  split
  · rename_i yes
    have odd : block t%2 = 1 := by omega
    apply put (g:=1) (by decide)
    · rw [List.length_append,List.length_append,len]
      simp [start,odd,a2505,gate]
    simp [origin,odd]
  intro j a h; simp at h

theorem turn :
    SegmentAt D t i 0 (Compute.iteration D t i) := by
  unfold Compute.iteration Compute.send
  rw [← List.append_assoc]
  refine join (join (join (join through_high (quiet ?_)) ?_) (quiet ?_)) ?_
  · intro j
    unfold Compute.returned a2697 signalPair
    repeat' first
      | refine Section.append ?_ ?_
      | refine Section.chosen ?_
      | refine Section.cons ?_ ?_
      | exact Section.tcWait
      | exact Section.fence
      | exact Section.warpBarrier
      | exact Section.signal (by decide)
      | simp only [List.not_mem_nil, false_implies, implies_true]
  · apply put (g:=1-block t%2) (by omega)
    · simp [start,show 1-block t%2 ≠ block t%2 by omega, Nat.add_assoc]
    simp [origin,show 1-block t%2 ≠ block t%2 by omega]
  · intro j
    unfold a2735 releaseRow
    repeat' first
      | refine Section.append ?_ ?_
      | refine Section.optional ?_
      | refine Section.cons ?_ ?_
      | exact Section.fence
      | exact Section.bar
      | exact Section.signal (by decide)
      | simp only [List.not_mem_nil, false_implies, implies_true]
  rw [zero_add]
  exact exchange

end SegmentAt

end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.SegmentAt.turn
