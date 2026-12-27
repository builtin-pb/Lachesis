import Kernels.SparseAttention.SharedPRules

/-! # The fences bracket each run of four vector stores -/

namespace Lachesis.SparseAttention.Memory.Publication.Checks
open Front

variable {k : KLaunch} {t : Thread k} {q : Tree} {i j a r x y z : Nat}
    {f : Nat → Nat}

private theorem halves {next : Nat → Nat → Tree}
    (more : ∀ a b, Checks .start (next a b)) : Checks .start (Tree.softRead t j next) :=
  read fun _ _ => more _ _

private theorem combine {next : (Nat → Nat) → Tree}
    (more : ∀ a, Checks .start (next a)) : Checks .start (Tree.softAdd t i f next) := by
  iterate 8 refine halves fun _ _ => ?_
  exact remember fun _ => arrive (by omega) (more _)

private theorem scoreStore (more : Checks .start q) : Checks .start (Tree.softStore t f q) :=
  batch (fun _ _ _ rest => store rest) (bar more)

private theorem exchange {next : (Nat → Nat) → Tree}
    (more : ∀ f, Checks .start (next f)) : Checks .start (Tree.exchangeScores t i next) := by
  refine bar (wait (wait (fence ?_)))
  unfold Tree.scoreBlocks
  split <;>
    exact load fun _ _ => load fun _ _ =>
      complete (fence (arrive (by omega) (read fun _ _ => scoreStore (combine more))))

private theorem center {next : Nat → Nat → Nat → Bool → Tree}
    (more : ∀ a b c d, Checks .start (next a b c d)) :
    Checks .start (Tree.softCenter t x y z next) := by
  refine bar (read fun _ _ => remember fun _ => vote fun _ => ?_)
  split
  · exact remember fun _ => more _ _ _ _
  · exact more _ _ _ _

private theorem rescale (more : Checks .start q) : Checks .start (Tree.rescale t a q) := by
  refine fence (batch ?_ (fence more))
  intro u _ _ rest
  exact load fun _ _ => complete (remember fun _ => write (complete rest))

private theorem proxy {s : State} (more : Checks s q) :
    Checks .start (Tree.fence (.proxy (.sp .shared)) q) := by
  refine .ask (z := s) ⟨?_,?_,?_⟩ (fun _ _ => more)
  · rintro _ _ _ _ rfl
    simp [Four]
  · intro _ _ h; cases h
  · rintro _ _ _ _ _ rfl
    exact .inl rfl

private theorem vector {w : Nat} {ls : List (List Loc)} {xs : List Nat} {s : State}
    (later : s ≠ .sending) (more : Checks s q) : Checks .writing (Tree.store w ls xs q) := by
  refine .ask (z := s) ⟨fun _ _ _ _ _ _ => rfl,?_,?_⟩ (fun _ _ => more)
  · intro _ _ h; cases h
  · rintro ne _ _ _ _ rfl
    cases s
    · contradiction
    · exact .inr ⟨rfl,rfl⟩
    · contradiction

private theorem handoff {moves : Bool} (more : Checks .start q) :
    Checks .start (Tree.handoff t i j a moves f q) := by
  have out : Checks .start
      (Tree.fence (.proxy (.sp .shared)) (Tree.arrive t.1 229552 i t.2 0 q)) := by
    refine proxy (s := .sending) (.ask (z := .start) ⟨?_,fun _ _ _ => rfl,
      fun e => (e rfl).elim⟩ (fun _ _ => more))
    rintro _ _ _ _ rfl
    simp [Four]
  have cont : Checks .start (Tree.continuePV t j a moves
      (Tree.fence (.proxy (.sp .shared)) (Tree.arrive t.1 229552 i t.2 0 q))) := by
    unfold Tree.continuePV
    split
    · exact rescale out
    · exact out
  have pub : Checks .start (Tree.publishP t f (Tree.continuePV t j a moves
      (Tree.fence (.proxy (.sp .shared)) (Tree.arrive t.1 229552 i t.2 0 q)))) :=
    proxy (s := .writing) (vector (s := .writing) nofun (vector (s := .writing) nofun
      (vector (s := .writing) nofun (vector (s := .start) nofun cont))))
  unfold Tree.handoff Tree.previousPV
  split
  · exact pub
  · exact wait pub

private theorem tile {next : Nat → Nat → Nat → Tree}
    (more : ∀ a b c, Checks .start (next a b c)) :
    Checks .start (Tree.softTile t r i j x y z next) :=
  exchange fun _ => param (remember fun _ =>
    store (center fun _ _ _ _ => remember fun _ => handoff (more _ _ _)))

theorem tilesLoop {last : Nat → Nat → Nat → Tree} {m : Nat}
    (more : ∀ a b c, Checks .start (last a b c)) :
    Checks .start (Tree.softTiles t r last i j m x y z) := by
  induction m generalizing i j x y z with
  | zero => exact more _ _ _
  | succ m ih =>
    rw [Tree.softTiles]
    exact tile fun _ _ _ => ih

end Lachesis.SparseAttention.Memory.Publication.Checks
#print axioms Lachesis.SparseAttention.Memory.Publication.Checks.tilesLoop
