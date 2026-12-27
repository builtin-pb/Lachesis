import Kernels.SparseAttention.HangSoft

/-! # Row-end checkpoints and the optional output loads -/

namespace Lachesis.SparseAttention.Progress.Course
open Front Lachesis.Flow

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {m n p r e i j I a x y z w c o s : Nat} {ps : List Point} {q : Tree}
  {f : Nat → Nat} {live : Bool}

private theorem stats (more : Course H t m ps q) :
    Course H t m ps (Tree.softStats t r x z q) := by
  unfold Tree.softStats
  refine remember fun _ => param (store ?_)
  exact param (store more)

private theorem reciprocal {next : Bool → Nat → Tree}
    (more : ∀ a, Course H t (m+1) ps (next (H.ballot t.1 (wp t) m) a)) :
    Course H t m (call n :: ps) (Tree.softReciprocal t x y next) :=
  param (remember fun _ => vote (more _))

private theorem sums {next : Bool → Nat → Tree}
    (more : ∀ a, Course H t (m+2) ps (next (H.ballot t.1 (wp t) (m+1)) a)) :
    Course H t m (Progress.wait (n+15) 229568 (p+1) ::
      Progress.bar (n+16) .all :: call (n+17) :: ps) (Tree.softFinish t r p x y z next) := by
  refine wait (store (bar (read fun _ _ => remember fun _ => param ?_)))
  by_cases hi : t.2.val < 64
  · rw [ite_eq_left hi]
    refine remember fun _ => ?_
    exact stats (reciprocal more)
  · rw [ite_eq_right hi]
    exact reciprocal more

private theorem chunk (more : Course H t m ps q) :
    Course H t m ps (.ask (Output.chunk c o a f) fun _ _ => q) := by
  refine solo rfl rfl ?_ (fun _ _ => more)
  rintro _ _ _ ⟨v,_,rfl⟩
  simp [Dry,Op.blocks]

private theorem write (more : Course H t m ps q) :
    Course H t m ps (Tree.oWrite t s j a f q) :=
  idle (fun _ _ h => chunk h) more

private theorem send (more : Course H t (m+(if wp t < 2 then 1 else 0)) ps q) :
    Course H t m ((if wp t < 2 then [call n] else []) ++ ps) (Tree.oSend t r s j q) := by
  unfold Tree.oSend
  split
  · rename_i h
    rw [ite_eq_left h] at more
    refine fixedMeet (by simp) (by simp) ?_
    split
    · exact record (by simp [Dry,storeRec]) more
    · exact more
  · rename_i h
    rw [ite_eq_right h] at more
    exact more

private theorem outBar (more : Course H t (m+1) ps q) :
    Course H t m (Progress.bar n .all :: ps) (Tree.oBarrier t j q) := by
  refine fence ?_
  split
  · exact fence (bar more)
  · exact bar more

private theorem outBatch
    (more : Course H t (m+calls (Progress.batch (wp t) e live j)) ps q) :
    Course H t m (Progress.batch (wp t) e live j ++ ps) (Tree.oBatch t r s j live a q) := by
  have num : calls (Progress.batch (wp t) e live j) =
      (if live then 2 else 0) + 1 + (if wp t < 2 then 1 else 0) := by
    unfold Progress.batch
    split_ifs <;> rfl
  rw [num,← Nat.add_assoc,← Nat.add_assoc] at more
  cases live <;> simp only [Tree.oBatch,Progress.batch,Bool.false_eq_true,↓reduceIte,
    List.append_assoc,List.nil_append,List.cons_append,Nat.add_zero] at more ⊢
  · exact write (outBar (send more))
  · exact transfer fun _ _ => tcWait (write (outBar (send more)))

private theorem batches {js : List Nat}
    (more : Course H t (m+calls (js.flatMap (Progress.batch (wp t) e live))) ps q) :
    Course H t m (js.flatMap (Progress.batch (wp t) e live) ++ ps)
      (js.foldr (fun j => Tree.oBatch t r s j live a) q) := by
  induction js generalizing m with
  | nil => exact more
  | cons j js ih =>
    rw [List.flatMap_cons,List.append_assoc,List.foldr_cons]
    refine outBatch (ih ?_)
    rw [List.flatMap_cons,calls_append,← Nat.add_assoc] at more
    exact more

theorem rowEnd {raw : Nat}
    (more : Course H t (m+calls (finish H t ⟨r,p,I⟩ m)) ps q) :
    Course H t m (finish H t ⟨r,p,I⟩ m ++ ps)
      (Tree.softFinish t r p x y z fun l a =>
        Tree.output t r (I+tiles k r-1) l a (Tree.response t.1 p t.2 raw q)) := by
  unfold finish at *
  dsimp only [Job.endTile] at *
  rw [List.append_assoc,List.append_assoc]
  refine sums fun _ => wait (fence (fence (batches ?_)))
  rw [calls_append,calls_append,← Nat.add_assoc] at more
  have num : calls (Progress.reply k t.2 ⟨r,p,I⟩) = 0 := rfl
  rw [num,Nat.add_zero,← Nat.add_assoc] at more
  exact record (by simp [Dry]) (reply more)

end Lachesis.SparseAttention.Progress.Course
#print axioms Lachesis.SparseAttention.Progress.Course.rowEnd
