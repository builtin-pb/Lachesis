import Kernels.FA4Backward.Main.TrafficAccess

/-! # Only the elected lane's multiply instructions access shared data -/

namespace Lachesis.Backward.Main.Traffic
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record} {a : Act}
  {H : History S} {e : H.E} {l : Place} {c p n i j k m x pc : Nat} {u : Told}
  {pos : S.Thread → Nat → Nat} {P : Place → Prop}

namespace Multiply
open Section Issuer Chunks Main.Bundle

def actual (D : Setup S) (t : S.Thread) (a : Act) :=
  lane t = leader D t ∧ ∃ p : Product t, a = .mma p

theorem picked_ops {g : List Act}
    (ok : ∀ y ∈ g, ∃ p : Product t, y = .mma p) :
    ∀ y ∈ picked D t pc g, Section t (actual D t) y := by
  refine cons .elect ?_
  unfold gate
  split
  · exact fun y hy => .access ⟨by assumption,ok y hy⟩
  simp

theorem group {xs : Nat → Product t} :
    ∀ y ∈ eight D t pc xs, Section t (actual D t) y := by
  refine picked_ops ?_
  intro y hy
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
  exact ⟨_,rfl⟩

theorem query {q : Nat} :
    ∀ y ∈ Chunks.dq D t i q, Section t (actual D t) y := by
  intro y hy
  obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp hy
  unfold dqIssue at hit
  exact picked_ops (fun _ h => ⟨_,List.mem_singleton.mp h⟩) y hit

theorem both (hp : p ∈ Init.offsets) :
    ∀ y ∈ report D t pc p, Section t (actual D t) y :=
  chosen (one (.report hp))


theorem initial : ∀ y ∈ warm D t, Section t (actual D t) y := by
  unfold warm a887 a960 a1026
  repeat' first
    | exact query
    | refine Section.append ?_ ?_
    | exact both (by decide)
    | exact group
    | refine Section.cons ?_ ?_
    | exact Section.broadcast
    | exact Section.fence
    | exact Section.poll (by decide)
    | simp only [List.not_mem_nil,false_implies,implies_true]

theorem middle : ∀ y ∈ turn D t i, Section t (actual D t) y := by
  unfold turn a1114 a1117 a1208 a1210 a1280 a1398 a1404 aK
  repeat' first
    | exact query
    | refine Section.append ?_ ?_
    | exact both (by decide)
    | exact group
    | refine Section.cons ?_ ?_
    | exact Section.broadcast
    | exact Section.fence
    | exact Section.poll (by decide)
    | simp only [List.not_mem_nil,false_implies,implies_true]

theorem last : ∀ y ∈ a1446 D t i, Section t (actual D t) y := by
  unfold a1446 a1507 aK
  repeat' first
    | exact query
    | refine Section.append ?_ ?_
    | exact both (by decide)
    | exact group
    | refine Section.cons ?_ ?_
    | exact Section.broadcast
    | exact Section.fence
    | exact Section.poll (by decide)
    | simp only [List.not_mem_nil,false_implies,implies_true]

theorem script : ∀ y ∈ products D t, Section t (actual D t) y := by
  unfold products
  refine Section.append initial (Section.cons (.poll (by decide)) (Section.append ?_ last))
  intro y hy
  obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp hy
  exact middle (i:=j) y hit

theorem odd_report {rel : Bool} (hp : p ∈ Init.offsets) :
    ∀ y ∈ Odd.report D t pc p i rel, Section t (fun _ => False) y := by
  unfold Odd.report
  refine cons (.poll hp) (chosen (Section.append ?_ (one (.signal hp))))
  cases rel
  · simp
  exact one .fence

theorem odd : ∀ y ∈ Odd.program D t, Section t (fun _ => False) y := by
  unfold Odd.program Odd.start Odd.endTile
  refine Section.append (Section.append (Section.append (Section.append (odd_report (by decide))
    (odd_report (by decide))) (odd_report (by decide))) ?_) (odd_report (by decide))
  intro y hy
  obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp hy
  suffices ∀ x ∈ Odd.step D t j, Section t (fun _ => False) x from this y hit
  unfold Odd.step
  exact Section.append (Section.append (odd_report (by decide)) (odd_report (by decide)))
    (odd_report (by decide))

end Multiply
end Lachesis.Backward.Main.Traffic
#print axioms Lachesis.Backward.Main.Traffic.Multiply.script
