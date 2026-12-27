import Kernels.SparseAttention.GrantTransfer

/-! # Consumer tile barriers and the two kinds of transfer groups -/

namespace Lachesis.SparseAttention.Grant.Checks
open Front

variable {k : KLaunch} {t : Thread k} {q : Tree} {n i j a r x y z : Nat}
    {f : Nat → Nat}

private theorem halves {next : Nat → Nat → Tree}
    (more : ∀ a b, Checks t.1 n .clean (next a b)) :
    Checks t.1 n .clean (Tree.softRead t j next) :=
  read fun _ _ => more _ _

private theorem combine {next : (Nat → Nat) → Tree}
    (more : ∀ a, Checks t.1 n .clean (next a)) :
    Checks t.1 n .clean (Tree.softAdd t i f next) := by
  iterate 8 refine halves fun _ _ => ?_
  exact remember fun _ => arrive (more _)

private theorem localBar : Soft.sync (wp t) ≠ .all := by
  unfold Soft.sync
  split <;> decide

private theorem scoreStore (more : Checks t.1 n .clean q) :
    Checks t.1 n .clean (Tree.softStore t f q) :=
  batch (f := fun _ => n) (st := fun _ => .clean)
    (fun _ _ _ rest => store rest) (other localBar more)

private theorem exchange {next : (Nat → Nat) → Tree}
    (more : ∀ f, Checks t.1 (n+1) .clean (next f)) :
    Checks t.1 (n+1) .clean (Tree.exchangeScores t i next) := by
  refine other localBar (wait (wait (fence ?_)))
  unfold Tree.scoreBlocks
  split <;>
    exact load (by omega) (by nofun) fun _ _ =>
      load (by omega) (by intro x eq; cases eq; rfl) fun _ _ =>
      complete (finish (arrive (read fun _ _ => scoreStore (combine more))))

private theorem center {next : Nat → Nat → Nat → Bool → Tree}
    (more : ∀ a b c d, Checks t.1 n .clean (next a b c d)) :
    Checks t.1 (n+1) .clean (Tree.softCenter t x y z next) := by
  refine bar (fun _ => rfl) (read fun _ _ => remember fun _ => vote fun _ => ?_)
  split
  · exact remember fun _ => more _ _ _ _
  · exact more _ _ _ _

private theorem rescale (pos : 0 < n) (more : Checks t.1 n .clean q) :
    Checks t.1 n .clean (Tree.rescale t a q) := by
  refine fence (batch (f := fun _ => n) (st := fun u => if u = 0 then .clean else .ready)
    ?_ (finish more))
  intro u _ _ rest
  exact load pos (by intro x; split <;> nofun)
    fun _ _ => complete (remember fun _ => write pos (complete rest))

private theorem handoff {moves : Bool} (pos : 0 < n) (more : Checks t.1 n .clean q) :
    Checks t.1 n .clean (Tree.handoff t i j a moves f q) := by
  have out : Checks t.1 n .clean
      (Tree.fence (.proxy (.sp .shared)) (Tree.arrive t.1 229552 i t.2 0 q)) :=
    fence (arrive more)
  have cont : Checks t.1 n .clean (Tree.continuePV t j a moves
      (Tree.fence (.proxy (.sp .shared)) (Tree.arrive t.1 229552 i t.2 0 q))) := by
    unfold Tree.continuePV
    split
    · exact rescale pos out
    · exact out
  have pub : Checks t.1 n .clean (Tree.publishP t f _) :=
    fence (batch (f := fun _ => n) (st := fun _ => .clean)
      (fun _ _ _ rest => store rest) cont)
  unfold Tree.handoff Tree.previousPV
  split
  · exact pub
  · exact wait pub

private theorem tile {next : Nat → Nat → Nat → Tree}
    (pos : 0 < n) (more : ∀ a b c, Checks t.1 n .clean (next a b c)) :
    Checks t.1 (n+1) .clean (Tree.softTile t r i j x y z next) :=
  exchange fun _ => param (remember fun _ =>
    store (center fun _ _ _ _ => remember fun _ => handoff pos (more _ _ _)))

theorem tilesLoop {last : Nat → Nat → Nat → Tree} {m : Nat}
    (pos : 0 < n) (more : ∀ a b c, Checks t.1 n .clean (last a b c)) :
    Checks t.1 (n+m) .clean (Tree.softTiles t r last i j m x y z) := by
  induction m generalizing i j x y z with
  | zero => exact more _ _ _
  | succ m ih =>
    rw [Tree.softTiles]
    exact tile (n := n+m) (by omega) (fun _ _ _ => ih)

end Lachesis.SparseAttention.Grant.Checks
#print axioms Lachesis.SparseAttention.Grant.Checks.tilesLoop
