import Kernels.SparseAttention.MaskPairs

namespace Lachesis.SparseAttention.MaskRole.Watch
open Front
variable {k : KLaunch} {t : Thread k} {q : Tree} {i j a r x y z : Nat} {f : Nat → Nat}

private theorem halves {next : Nat → Nat → Tree} (hw : wp t < 4) (hj : j < 8)
    (more : ∀ a b, Watch t (next a b)) : Watch t (Tree.softRead t j next) := by
  refine read ?_ fun _ _ => more _ _
  intro l hl c b hb
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
  have := List.mem_range.mp hu
  exact clear (by unfold Soft.exchange ln; omega) _ (.head _) c b hb

private theorem combine {next : (Nat → Nat) → Tree} (hw : wp t < 4)
    (more : ∀ a, Watch t (next a)) : Watch t (Tree.softAdd t i f next) := by
  iterate 8 refine halves hw (by decide) fun _ _ => ?_
  exact remember fun _ => arrive (more _)

private theorem exchange {next : (Nat → Nat) → Tree} (hw : wp t < 4)
    (more : ∀ f, Watch t (next f)) : Watch t (Tree.exchangeScores t i next) := by
  refine bar (wait (wait (fence ?_)))
  unfold Tree.scoreBlocks
  split <;>
    exact load fun _ _ => load fun _ _ => loadMask hw fun _ =>
      batch (fun _ _ _ tail => store hw tail) (bar (combine hw more))
private theorem center {next : Nat → Nat → Nat → Bool → Tree}
    (more : ∀ a b c d, Watch t (next a b c d)) :
    Watch t (Tree.softCenter t x y z next) := by
  refine bar (read (clear (by omega)) fun _ _ => remember fun _ => vote fun _ => ?_)
  split
  · exact remember fun _ => more _ _ _ _
  · exact more _ _ _ _

private theorem rescale (more : Watch t q) : Watch t (Tree.rescale t a q) := by
  refine fence (batch ?_ (fence more))
  intro u _ _ rest
  exact load fun _ _ => complete (remember fun _ => write (complete rest))

private theorem handoff {moves : Bool} (hw : wp t < 4) (more : Watch t q) :
    Watch t (Tree.handoff t i j a moves f q) := by
  have cont : Watch t (Tree.continuePV t j a moves
      (Tree.fence (.proxy (.sp .shared)) (Tree.arrive t.1 229552 i t.2 0 q))) := by
    unfold Tree.continuePV
    split
    · exact rescale (fence (arrive more))
    · exact fence (arrive more)
  unfold Tree.handoff Tree.previousPV
  split
  · exact fence (batch (fun _ _ _ tail => store hw tail) cont)
  · exact wait (fence (batch (fun _ _ _ tail => store hw tail) cont))

private theorem tile {next : Nat → Nat → Nat → Tree}
    (hw : wp t < 4) (more : ∀ a b c, Watch t (next a b c)) :
    Watch t (Tree.softTile t r i j x y z next) :=
  exchange hw fun _ => param (remember fun _ =>
    store hw (center fun _ _ _ _ => remember fun _ => handoff hw (more _ _ _)))

theorem tilesLoop {last : Nat → Nat → Nat → Tree} {m : Nat}
    (hw : wp t < 4) (more : ∀ a b c, Watch t (last a b c)) :
    Watch t (Tree.softTiles t r last i j m x y z) := by
  induction m generalizing i j x y z with
  | zero => exact more _ _ _
  | succ m ih =>
    rw [Tree.softTiles]
    exact tile hw fun _ _ _ => ih

end Lachesis.SparseAttention.MaskRole.Watch
