import Kernels.SparseAttention.SharedPTiles

/-! # Only the handoff writes the four-word vectors -/

namespace Lachesis.SparseAttention.Memory.Publication.Checks
open Front

variable {k : KLaunch} {t : Thread k} {q : Tree} {p i j a r x y z I : Nat} {live : Bool}

private theorem send (more : Checks .start q) : Checks .start (Tree.oSend t r i j q) := by
  unfold Tree.oSend
  split
  · refine elect ?_
    split
    · exact record (by simp [Four,storeRec]) more
    · exact more
  · exact more

private theorem chunks {f : Nat → Nat} (more : Checks .start q) :
    Checks .start (Tree.oWrite t i j a f q) := by
  refine batch ?_ more
  intro v _ _ rest
  refine idle rfl ?_ (fun _ _ => rest)
  rintro _ _ _ _ ⟨_,_,rfl⟩
  simp [Four]

private theorem output (more : Checks .start q) : Checks .start (Tree.output t r i live a q) := by
  refine wait (fence (fence (batch ?_ (record (by simp [Four]) more))))
  intro j _ tail rest
  have ending : Checks .start (Tree.oBarrier t j (Tree.oSend t r (i%3) j tail)) := by
    refine fence ?_
    split
    · exact fence (bar (send rest))
    · exact bar (send rest)
  cases live with
  | false =>
    simp only [Tree.oBatch,Bool.false_eq_true,↓reduceIte]
    exact chunks ending
  | true =>
    simp only [Tree.oBatch,↓reduceIte]
    exact load (fun _ _ => complete (chunks ending))

private theorem stats (more : Checks .start q) : Checks .start (Tree.softStats t r x z q) := by
  simp only [Tree.softStats]
  refine remember fun _ => ?_
  exact param (store (param (store more)))

private theorem reciprocal {next : Bool → Nat → Tree}
    (more : ∀ l a, Checks .start (next l a)) : Checks .start (Tree.softReciprocal t x y next) :=
  param (remember fun _ => vote fun _ => more _ _)

private theorem terminal {next : Bool → Nat → Tree}
    (more : ∀ l a, Checks .start (next l a)) : Checks .start (Tree.softFinish t r p x y z next) := by
  refine wait (store (bar (read fun _ _ => remember fun _ => param ?_)))
  by_cases hl : t.2.val < 64
  · rw [ite_eq_left hl]
    exact remember fun _ => stats (reciprocal more)
  · rw [ite_eq_right hl]
    exact reciprocal more

private theorem count (more : Checks .start q) : Checks .start (Tree.length k r q) := by
  refine idle rfl ?_ (fun _ _ => more)
  rintro _ _ _ _ rfl
  simp [Four,wordsAt]

private theorem row (more : Checks .start q) : Checks .start (Tree.softRow t r p I q) :=
  param (count (record (by simp [Four]) (arrive (by decide)
    (tilesLoop fun _ _ _ => terminal fun _ _ => output more))))

theorem program {xs : List Nat} (hw : wp t < 4) : Checks .start (Tree.program t xs) := by
  refine prologue ?_
  rw [Tree.dispatch,ite_eq_left hw]
  refine param ?_
  suffices ∀ r p I, Checks .start (Tree.softRows t r p I xs) from this _ _ _
  induction xs with
  | nil =>
    intro r p I
    rw [Tree.softRows]
    refine record (by simp [Four]) ?_
    have bye : Checks .start Tree.exit := record (by simp [Four]) .done
    split
    · exact meeting fun _ _ => bye
    · exact bye
  | cons raw xs ih =>
    intro r p I
    rw [Tree.softRows]
    exact row (wait (read fun _ _ => arrive (by decide) (ih _ _ _)))

end Lachesis.SparseAttention.Memory.Publication.Checks
#print axioms Lachesis.SparseAttention.Memory.Publication.Checks.program
