import Kernels.FA4Backward.Main.TrafficAccess

/-! # The three shared operands of a compute turn -/

namespace Lachesis.Backward.Main.Traffic
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record} {a : Act}
  {H : History S} {e : H.E} {l : Place} {c p n i j k m x pc : Nat} {u : Told}
  {pos : S.Thread → Nat → Nat} {P : Place → Prop}

namespace Turn
open Compute Section

inductive Operand (t : S.Thread) : Act → Prop where
  | stats {dot} {g j : Nat} : Operand t (Stats.action t dot g j)
  | spill {o j : Nat} (part : o ∈ [132096,181248,197632]) (bound : j < 4) :
      Operand t (.store4 t (offset t o j))
  | copy : Operand t (Compute.copy t)

theorem chunks {dot : Bool} {g : Nat} :
    ∀ a ∈ Stats.actions t dot g, Section t (Operand t) a := by
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact .access .stats

theorem stores (hp : p ∈ [132096,181248,197632]) :
    ∀ a ∈ Compute.writes t p, Section t (Operand t) a := by
  intro a ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  exact .access (.spill hp (List.mem_range.mp hj))

theorem prepared : ∀ a ∈ Compute.before t, Section t (fun _ => False) a :=
  cons .bar (cons .broadcast (one .broadcast))

theorem scores :
    ∀ a ∈ probabilities D t i, Section t (Operand t) a := by
  unfold probabilities a1723 a1735 a1769 prior post96 probActs notify a2358 signalPair releaseRow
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

theorem halves : ∀ a ∈ lowActs t i ++ highActs t i, Section t (Operand t) a := by
  unfold lowActs highActs a2375 a2392 a2500 a2544 a2652 reuse a2505 a2654
  repeat' first
    | refine Section.append ?_ ?_
    | exact chunks
    | exact stores (by decide)
    | refine Section.optional ?_
    | refine Section.cons ?_ ?_
    | exact Section.bar
    | exact Section.tcLoad
    | exact Section.tcStore
    | exact Section.tcWait
    | exact Section.fence
    | exact Section.poll (by decide)
    | simp only [List.not_mem_nil, false_implies, implies_true]

theorem rest :
    ∀ a ∈ Compute.returned D t ++ Compute.writes t 132096 ++ Compute.send t, Section t (Operand t) a := by
  unfold Compute.returned a2697 signalPair Compute.send a2735 releaseRow a2740 a2743
  repeat' first
    | refine Section.append ?_ ?_
    | exact stores (by decide)
    | refine Section.chosen ?_
    | refine Section.optional ?_
    | refine Section.cons ?_ ?_
    | exact Section.bar
    | exact Section.tcWait
    | exact Section.fence
    | exact Section.warpBarrier
    | exact Section.signal (by decide)
    | exact Section.access Operand.copy
    | simp only [List.not_mem_nil, false_implies, implies_true]

theorem script : ∀ a ∈ Compute.iteration D t i, Section t (Operand t) a := by
  unfold Compute.iteration
  have parts := Section.append (scores (i:=i) (D:=D) (t:=t)) (Section.append (halves (i:=i)) (rest (D:=D)))
  simpa only [List.append_assoc] using parts

end Turn
end Lachesis.Backward.Main.Traffic
#print axioms Lachesis.Backward.Main.Traffic.Turn.script
