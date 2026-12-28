import Kernels.FA4Backward.Main.TrafficRegion
import Kernels.FA4Backward.Main.ComputeValuePhases

/-! # The two statistics intervals of one compute turn

A linear copy supplies the two LSE halves before barrier three's
second visit, and the dot halves before its fifth visit. Only weak
reads from those intervals can consume the DMA statistics. -/

namespace Lachesis.Backward.Main.Traffic
open Front Setup Script Compute Section

set_option maxRecDepth 15000
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {t : S.Thread} {g i j k pc : Nat} {b : Bool}
    {e : Option Bool} {a : Act} {f l : List Act}

def StatAction (t : S.Thread) (b : Bool) (a : Act) :=
  ∃ g < 2, ∃ k < 8, a = Stats.action t b g k

def Parts (t : S.Thread) (e : Option Bool) (a : Act) :=
  (∃ b, e = some b ∧ StatAction t b a) ∨
    (∃ o k, o ∈ [132096,181248,197632] ∧ k < 4 ∧ a = .store4 t (Compute.offset t o k)) ∨
      a = Compute.copy t

private theorem chunks (hg : g < 2) :
    ∀ a ∈ Stats.actions t b g, Section t (Parts t (some b)) a := by
  intro a ha
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
  exact .access (.inl ⟨b,rfl,g,hg,k,List.mem_range.mp hk,rfl⟩)

private theorem stores (hk : k ∈ [132096,181248,197632]) :
    ∀ a ∈ Compute.writes t k, Section t (Parts t e) a := by
  intro a ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  exact .access (.inr (.inl ⟨k,j,hk,List.mem_range.mp hj,rfl⟩))

def logs (D : Setup S) (t : S.Thread) (i : Nat) :=
  a1735 t ++ a1769 D t i ++ probActs t

def gap (D : Setup S) (t : S.Thread) (i : Nat) :=
  Compute.notify D t ++ a2375 t i

def dots (t : S.Thread) (i : Nat) :=
  a2392 t ++ Stats.actions t true 0 ++ a2500 t ++ highActs t i

def lastPart (D : Setup S) (t : S.Thread) :=
  Compute.returned D t ++ Compute.writes t 132096 ++ Compute.send t

theorem log_part :
    ∀ a ∈ logs D t i, Section t (Parts t (some false)) a := by
  unfold logs a1735 a1769 prior post96 probActs
  repeat' first
    | refine Section.append ?_ ?_
    | exact chunks (by decide)
    | refine Section.chosen ?_
    | refine Section.optional ?_
    | refine Section.cons ?_ ?_
    | exact Section.bar
    | exact Section.tcLoad
    | exact Section.tcStore
    | exact Section.tcWait
    | exact Section.fence
    | exact Section.warpBarrier
    | exact Section.signal (by decide)
    | simp only [List.not_mem_nil,false_implies,implies_true]

theorem start_part :
    ∀ a ∈ a1723 t i, Section t (Parts t none) a :=
  cons (.poll (by decide)) (cons (.poll (by decide)) (one .fence))

theorem middle_part :
    ∀ a ∈ gap D t i, Section t (Parts t none) a := by
  unfold gap Compute.notify a2358 signalPair releaseRow a2375
  repeat' first
    | refine Section.append ?_ ?_
    | refine Section.chosen ?_
    | refine Section.optional ?_
    | refine Section.cons ?_ ?_
    | exact Section.bar
    | exact Section.tcWait
    | exact Section.fence
    | exact Section.poll (by decide)
    | exact Section.signal (by decide)
    | simp only [List.not_mem_nil,false_implies,implies_true]

theorem dot_part : ∀ a ∈ dots t i, Section t (Parts t (some true)) a := by
  unfold dots highActs a2392 a2500 a2544 a2652 reuse a2505 a2654
  repeat' first
    | refine Section.append ?_ ?_
    | exact chunks (by decide)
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

theorem last_part :
    ∀ a ∈ lastPart D t, Section t (Parts t none) a := by
  unfold lastPart Compute.returned a2697 signalPair Compute.send a2735 releaseRow a2740 a2743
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
    | exact Section.access (.inr (.inr rfl))
    | simp only [List.not_mem_nil, false_implies, implies_true]

theorem partition (D : Setup S) (t : S.Thread) (i : Nat) :
    Compute.iteration D t i = a1723 t i ++ (logs D t i ++
      (gap D t i ++ (dots t i ++ lastPart D t))) := by
  simp only [iteration,probabilities,lowActs,logs,gap,dots,lastPart,List.append_assoc]

end Lachesis.Backward.Main.Traffic
#print axioms Lachesis.Backward.Main.Traffic.partition
