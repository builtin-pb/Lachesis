import Kernels.SparseAttention.HangEnd
import Kernels.SparseAttention.HangGather

/-! # A complete checkpoint schedule, from the entry point to exit -/

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {m n p r I j x y z : Nat} {xs : List Nat} {ps : List Point} {q : Tree}

namespace Course

theorem tilesLoop {last : Nat → Nat → Nat → Tree}
    (more : ∀ a b c, Course H t (m+calls (loop H t I (List.range' j n) m)) ps (last a b c)) :
    Course H t m (loop H t I (List.range' j n) m ++ ps)
      (Tree.softTiles t r last (I+j) j n x y z) := by
  induction n generalizing j x y z m with
  | zero => exact more _ _ _
  | succ n ih =>
    simp only [List.range'_succ,loop,calls_append,← Nat.add_assoc] at more
    rw [List.range'_succ,loop,List.append_assoc,Tree.softTiles,Nat.add_assoc I j 1]
    exact softTile (fun _ _ _ => ih more)

private theorem endLane : Course H t m (if wp t = 3 then [call n] else []) (Tree.softExit t) := by
  refine record (by simp [Dry]) ?_
  split
  · refine fixedMeet ?_ ?_ exit
    · intros; split <;> simp
    · intro a b st h e he
      split at h <;> simp at h
      subst st
      simp at he
      rcases he with rfl|rfl <;> rfl
  · exact exit

theorem softRows : Course H t m (soft H t (route k r p I xs) m I) (Tree.softRows t r p I xs) := by
  induction xs generalizing r p I m with
  | nil => exact endLane
  | cons raw xs ih =>
    rw [Tree.softRows,Tree.softRow,route,soft]
    dsimp only [softJob,Job.endTile]
    have noCall (n a b c : Nat) (qs : List Point) : calls (give n a b c :: qs) = calls qs := by
      simp [calls,List.countP_cons,give,Kind.meets]
    rw [List.cons_append,List.append_assoc,noCall,calls_append,← Nat.add_assoc,List.range_eq_range']
    refine param (nc (record (by simp [Dry]) (arrive ?_)))
    exact tilesLoop (I := I) (j := 0) (fun _ _ _ => rowEnd ih)

private theorem publish {pc : Nat} {words : List (Nat × MbCount)}
    (more : Course H t (m+1) ps q) :
    Course H t m (call n :: ps) (Tree.publish t pc words q) := by
  refine electedCall ?_
  split
  · exact idle (fun _ _ cont => record (by simp [Dry,Op.blocks]) cont) (fence more)
  · exact more

private theorem allocation (more : Course H t 5 ps q) :
    Course H t 2 (⟨3,.reserve⟩ :: call 4 :: call 5 :: ps) (Tree.reserve t q) := by
  refine reserve (barWarp (read fun _ _ => fixedMeet ?_ ?_ more))
  · intros; split <;> simp
  · intro a b st h e he
    split at h <;> simp at h
    subst st
    simp at he
    subst e
    rfl

theorem prologue (more : Course H t (initialMeetings t) ps q) :
    Course H t 0 (opening (wp t) ++ ps) (Tree.prologue t q) := by
  by_cases w : wp t = 2
  · simp only [Tree.prologue,Tree.prepare,opening,initialMeetings,w,↓reduceIte,
      List.cons_append,List.nil_append] at more ⊢
    exact shuffle (shuffle (allocation (bar more)))
  by_cases u : wp t = 1
  · simp only [Tree.prologue,Tree.prepare,opening,initialMeetings,u,↓reduceIte,show 1 ≠ (2:Nat) by decide,
      show 1 < (2:Nat) by decide,List.cons_append,List.nil_append] at more ⊢
    exact shuffle (shuffle (publish (bar more)))
  by_cases v : wp t = 0
  · simp only [Tree.prologue,Tree.prepare,opening,initialMeetings,v,↓reduceIte,show 0 ≠ (2:Nat) by decide,
      show 0 ≠ (1:Nat) by decide,show 0 < (2:Nat) by decide,List.cons_append,List.nil_append] at more ⊢
    exact shuffle (shuffle (publish (bar more)))
  simp only [Tree.prologue,Tree.prepare,opening,initialMeetings,w,u,v,show ¬ wp t < 2 by omega,
    ↓reduceIte,List.cons_append,List.nil_append] at more ⊢
  exact shuffle (shuffle (bar more))

end Course

theorem program (H : History k d) (t : Thread k) :
    Course H t 0 (itinerary H t) (Tree.program t (tasks k H.runs t.1)) := by
  refine Course.prologue ?_
  split
  · rename_i h
    rw [Tree.dispatch,ite_eq_left h]
    exact Course.param Course.softRows
  · exact Course.producers (by omega)

end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.program
