import Kernels.SparseAttention.MaskReader

/-! # Mask reads are confined to the score exchange -/

namespace Lachesis.SparseAttention.MaskRole.Watch
open Front

variable {k : KLaunch} {t : Thread k} {q : Tree} {p i j a r x y z I : Nat} {live : Bool}

private theorem send (more : Watch t q) : Watch t (Tree.oSend t r i j q) := by
  unfold Tree.oSend
  split
  · refine elect ?_
    split
    · exact record (by simp [Skip,Touch,storeRec]) more
    · exact more
  · exact more

private theorem chunks {f : Nat → Nat} (hw : wp t < 4) (more : Watch t q) :
    Watch t (Tree.oWrite t i j a f q) := by
  refine batch ?_ more
  intro v _ _ rest
  refine idle rfl ?_ (fun _ _ => rest)
  rintro _ _ _ _ ⟨_,_,rfl⟩
  simp [Skip,Touch,show wp t ≠ 9 by omega]

private theorem output (hw : wp t < 4) (more : Watch t q) : Watch t (Tree.output t r i live a q) := by
  refine wait (fence (fence (batch ?_ (record (by simp [Skip,Touch]) more))))
  intro j _ tail rest
  have ending : Watch t (Tree.oBarrier t j (Tree.oSend t r (i%3) j tail)) := by
    refine fence ?_
    split
    · exact fence (bar (send rest))
    · exact bar (send rest)
  cases live with
  | false =>
    simp only [Tree.oBatch,Bool.false_eq_true,↓reduceIte]
    exact chunks hw ending
  | true =>
    simp only [Tree.oBatch,↓reduceIte]
    exact load (fun _ _ => complete (chunks hw ending))

private theorem stats (hw : wp t < 4) (more : Watch t q) : Watch t (Tree.softStats t r x z q) := by
  simp only [Tree.softStats]
  refine remember fun _ => ?_
  exact param (store hw (param (store hw more)))

private theorem reciprocal {next : Bool → Nat → Tree}
    (more : ∀ l a, Watch t (next l a)) : Watch t (Tree.softReciprocal t x y next) :=
  param (remember fun _ => vote fun _ => more _ _)

private theorem terminal {next : Bool → Nat → Tree} (hw : wp t < 4)
    (more : ∀ l a, Watch t (next l a)) : Watch t (Tree.softFinish t r p x y z next) := by
  refine wait (store hw (bar (read (clear (by omega)) fun _ _ => remember fun _ => param ?_)))
  by_cases hl : t.2.val < 64
  · rw [ite_eq_left hl]
    exact remember fun _ => stats hw (reciprocal more)
  · rw [ite_eq_right hl]
    exact reciprocal more

private theorem row (hw : wp t < 4) (more : Watch t q) : Watch t (Tree.softRow t r p I q) :=
  param (nc (record (by simp [Skip,Touch]) (arrive
    (tilesLoop hw fun _ _ _ => terminal hw fun _ _ => output hw more))))

theorem consumer {xs : List Nat} (hw : wp t < 4) : Watch t (Tree.program t xs) := by
  refine prologue ?_
  rw [Tree.dispatch,ite_eq_left hw]
  refine param ?_
  suffices ∀ r p I, Watch t (Tree.softRows t r p I xs) from this _ _ _
  induction xs with
  | nil =>
    intro r p I
    rw [Tree.softRows]
    refine record (by simp [Skip,Touch]) ?_
    have bye : Watch t Tree.exit := record (by simp [Skip,Touch]) (fun _ => .done)
    split
    · exact meeting fun _ _ => bye
    · exact bye
  | cons raw xs ih =>
    intro r p I
    rw [Tree.softRows]
    exact row hw (wait (read (clear (by omega)) fun _ _ => arrive (ih _ _ _)))

end Lachesis.SparseAttention.MaskRole.Watch
#print axioms Lachesis.SparseAttention.MaskRole.Watch.consumer
