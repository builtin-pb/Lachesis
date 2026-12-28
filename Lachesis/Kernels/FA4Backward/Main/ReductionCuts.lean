import Kernels.FA4Backward.Main.ReductionMarks

/-! # The two barrier phases bracketing a dQ strip -/

namespace Lachesis.Backward.Main.Reduce.Shared
open Front Setup Exec Script
open FA4Causal (sm sm_eq)
open Load (Evidence Book)

set_option maxHeartbeats 800000
set_option maxRecDepth 12000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p s b g : Nat}
  {x y q f : H.E} {a : Act} {v : Val} {r : Record}


structure Gate (D : Setup S) (t : S.Thread) (j n : Nat) : Prop where
  tag : Named.Tag D t 4 j true
  phase : Named.phase D t 4 j = n

private theorem tag {pc : Nat} {l rest : List Act}
    (cut : Main.actions D t = l ++ [arrive4 t pc] ++ rest)
    (rank : l.length = j) (count : (l.filterMap (mark t)).length = n) :
    Gate D t j n := by
  have h : (Main.actions D t)[j]? = some (arrive4 t pc) := by
    rw [cut,← rank,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self] <;> rfl
  refine ⟨⟨nofun,pc,h⟩,?_⟩
  rw [phase_four D t (List.getElem?_eq_some_iff.mp h).1.le,cut,← rank,List.append_assoc,
    List.take_left,count]

theorem left_gate (D : Setup S) (hw : warp t < 4) (hn : n < 8*work D t) :
    Gate D t (leftAt D t n) (2*n) := by
  obtain ⟨rest,eq⟩ := frame D hw hn
  let front := before D t n ++ [Act.store4 t (offset t (n%8) 0),.store4 t (offset t (n%8) 1),
    fixed proxy]
  have cut : Main.actions D t = front ++ [arrive4 t (site (n%8)+7)] ++
      (issueActs D t (n/8) (n%8) ++ [arrive4 t (barPC (n%8))] ++ rest) := by
    simp only [eq,front,strip,writes4,List.append_assoc] <;> rfl
  apply tag cut
  · rw [leftAt,← front_size D t n]; simp [front]
  have none : [Act.store4 t (offset t (n%8) 0),.store4 t (offset t (n%8) 1),
      fixed proxy].filterMap (mark t) = [] := by
    simp only [List.filterMap_cons,List.filterMap_nil,Act.store4,fixed,mark_fixed] <;> rfl
  unfold front
  rw [List.filterMap_append,none,List.append_nil,prefix_marks]

theorem right_gate (D : Setup S) (hw : warp t < 4) (hn : n < 8*work D t) :
    Gate D t (rightAt D t n) (2*n+1) := by
  obtain ⟨rest,eq⟩ := frame D hw hn
  let xs := writes4 t (n%8) ++ issueActs D t (n/8) (n%8)
  have cut : Main.actions D t = before D t n ++ xs ++ [arrive4 t (barPC (n%8))] ++ rest := by
    simp only [eq,xs,strip,List.append_assoc]
  have size : width D t = xs.length+1 := by
    rw [← strip_size D t (n/8) (n%8),strip,List.length_append]
    rfl
  apply tag cut
  · rw [List.length_append,front_size,rightAt,size,Nat.add_sub_cancel]
  rw [List.filterMap_append,List.length_append,prefix_marks]
  have one : xs.filterMap (mark t) = [()] := by
    simp only [xs,writes4,Act.store4,fixed,List.filterMap_append,List.filterMap_cons,
      List.filterMap_nil,issue_free,mark_four,mark_fixed] <;> rfl
  rw [one]
  rfl

theorem stores (D : Setup S) (hw : warp t < 4) (hn : n < 8*work D t) (hj : j < 2) :
    (Main.actions D t)[startAt D t n+j]? = some (.store4 t (offset t (n%8) j)) := by
  apply hit D hw hn
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> rfl

theorem release (D : Setup S) (hw : warp t < 4) (hn : n < 8*work D t) :
    (Main.actions D t)[startAt D t n+2]? = some (fixed proxy) :=
  hit D hw hn rfl

theorem send (D : Setup S) (hw : warp t = 0) (el : lane t = leader D t)
    (hn : n < 8*work D t) :
    (Main.actions D t)[startAt D t n+5]? = some (copy D t (n/8) (n%8)) := by
  apply hit D (by omega : warp t < 4) hn
  simp only [strip,issueActs,picked,gate,hw,el,↓reduceIte] <;> rfl

theorem freeing (D : Setup S) (hw : warp t = 0) (el : lane t = leader D t)
    (hn : n < 8*work D t) :
    (Main.actions D t)[startAt D t n+6]? = some (fixed commit) ∧
    (Main.actions D t)[startAt D t n+7]? = some (fixed (wait 3)) ∧
    (Main.actions D t)[startAt D t n+8]? = some (fixed proxy) := by
  refine ⟨?_,?_,?_⟩
  all_goals
    apply hit D (by omega : warp t < 4) hn
    simp only [strip,issueActs,picked,gate,hw,el,↓reduceIte] <;> rfl

end Lachesis.Backward.Main.Reduce.Shared
#print axioms Lachesis.Backward.Main.Reduce.Shared.right_gate
#print axioms Lachesis.Backward.Main.Reduce.Shared.left_gate
