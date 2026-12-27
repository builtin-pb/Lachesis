import Kernels.SparseAttention.HangMeet
import Kernels.SparseAttention.HangCopy

/-! # Ordering the score exchange and probability handoff -/

namespace Lachesis.SparseAttention.Progress.Course
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {m n p r u i j I a x y z pc : Nat} {ps : List Point} {q : Tree}
  {f : Nat → Nat} {moves : Bool}

@[simp] theorem calls_append (xs ys : List Point) : calls (xs ++ ys) = calls xs + calls ys :=
  List.countP_append

theorem tcWait {flag : Bool} (more : Course H t (m+1) ps q) :
    Course H t m (call n :: ps) (Tree.tcWait t pc flag q) :=
  fixedMeet (by simp) (by simp) more

private theorem stripStep (more : Course H t (m+4) ps q) :
    Course H t m (strip i u ++ ps) (Tree.strip t a u q) :=
  transfer fun _ _ => tcWait (remember fun _ => transfer fun _ _ => tcWait more)

private theorem strips {us : List Nat}
    (more : Course H t (m+calls (us.flatMap (strip i))) ps q) :
    Course H t m (us.flatMap (strip i) ++ ps) (us.foldr (fun u => Tree.strip t a u) q) := by
  induction us generalizing m with
  | nil => exact more
  | cons u us ih =>
    rw [List.flatMap_cons,List.append_assoc,List.foldr_cons]
    refine stripStep (ih ?_)
    rw [List.flatMap_cons,calls_append,← Nat.add_assoc] at more
    exact more

private theorem scaled
    (more : Course H t (m+calls (scale i j moves)) ps q) :
    Course H t m (scale i j moves ++ ps) (Tree.continuePV t j a moves q) := by
  unfold Tree.continuePV scale at *
  split
  · rename_i h
    rw [ite_eq_left h] at more
    exact fence (strips (fence more))
  · rename_i h
    rw [ite_eq_right h] at more
    exact more

private theorem publishP (more : Course H t m ps q) :
    Course H t m ps (Tree.publishP t f q) :=
  fence (idle (fun _ _ cont => store cont) more)

private theorem handoff
    (more : Course H t (m+calls (scale i j moves)) ps q) :
    Course H t m ((if j = 0 then [] else
      [Progress.wait (time i+211) (229464+8*((i-1)%3)) ((i-1)/3+1)]) ++
        scale i j moves ++ afterScale t i :: ps) (Tree.handoff t i j a moves f q) := by
  unfold Tree.handoff Tree.previousPV
  rw [List.append_assoc]
  split
  · exact publishP (scaled (fence (arrive more)))
  · exact wait (publishP (scaled (fence (arrive more))))

private theorem exchange {next : (Nat → Nat) → Tree}
    (more : ∀ score, Course H t (m+5) ps (next score)) :
    let c := time i
    let b := Soft.sync (wp t)
    Course H t m
      (Progress.bar (c+200) b :: Progress.wait (c+201) (229432+8*(i%3)) (i/3+1) ::
       Progress.wait (c+202) (229576+8*(i%3)) (i/3+1) :: call (c+203) :: call (c+204) ::
       call (c+205) :: give (c+206) 229544 i t.2 :: Progress.bar (c+207) b ::
       give (c+208) (229600+8*(i%3)) (i/3) t.2 :: ps) (Tree.exchangeScores t i next) := by
  refine bar (wait (wait (fence ?_)))
  unfold Tree.scoreBlocks
  split <;> refine transfer fun _ _ => transfer fun _ _ =>
    tcWait (fence (arrive (read fun _ _ => ?_)))
  all_goals
    iterate 8 refine store ?_
    refine bar ?_
    iterate 8 refine read fun _ _ => ?_
    exact remember fun _ => arrive (more _)

private theorem center {next : Nat → Nat → Nat → Bool → Tree}
    (more : ∀ x y a, Course H t (m+2) ps (next x y a (H.ballot t.1 (wp t) (m+1)))) :
    Course H t m (Progress.bar n .all :: call p :: ps)
      (Tree.softCenter t x y z next) := by
  refine bar (read fun _ _ => remember fun _ => vote ?_)
  split
  · rename_i h
    rw [h] at more
    exact remember fun _ => more _ _ _
  · rename_i h
    rw [Bool.eq_false_iff.mpr h] at more
    exact more _ _ _

theorem softTile {next : Nat → Nat → Nat → Tree}
    (more : ∀ x y z, Course H t (m+calls (tile H t i j m)) ps (next x y z)) :
    Course H t m (tile H t i j m ++ ps) (Tree.softTile t r i j x y z next) := by
  have count : calls (beforeScale t i j) = 7 := by unfold beforeScale; split <;> rfl
  have len : calls [afterScale t i] = 0 := rfl
  simp only [tile,calls_append,count,len,Nat.add_zero,← Nat.add_assoc] at more
  simp only [tile,beforeScale,List.append_assoc,List.cons_append,List.nil_append]
  refine exchange fun _ => param (remember fun _ => store (center fun _ _ _ =>
    remember fun _ => ?_))
  rw [← List.append_assoc]
  exact handoff (more _ _ _)

end Lachesis.SparseAttention.Progress.Course
#print axioms Lachesis.SparseAttention.Progress.Course.softTile
