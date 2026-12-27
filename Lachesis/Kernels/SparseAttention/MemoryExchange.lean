import Kernels.SparseAttention.MemoryLane

/-! # Two Tensor Memory reads at the beginning of each softmax tile -/

namespace Lachesis.SparseAttention.Memory.Checks
open Front

variable {k : KLaunch} {t : Thread k} {P : Sites} {s : Cursor} {q : Tree}
    {r i j I x y z : Nat} {f : Nat → Nat}

private theorem halves {next : Nat → Nat → Tree} (hw : wp t < 4) (hj : j < 8)
    (more : ∀ a b, Checks P s (next a b)) : Checks P s (Tree.softRead t j next) := by
  refine read ?_ (fun _ _ => more _ _)
  intro fp hfp
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hfp
  rw [List.mem_range] at hu
  refine Clean.shared fun v hv => Safe.shared ?_
  unfold Soft.exchange ln
  omega

private theorem combine {next : (Nat → Nat) → Tree} (hw : wp t < 4)
    (more : ∀ a, Checks P (.reset (masksDone t i)) (next a)) :
    Checks P s (Tree.softAdd t i f next) := by
  iterate 8 refine halves hw (by decide) fun _ _ => ?_
  exact remember fun _ => arrive (by omega) (more _)

private theorem scoreStore (hw : wp t < 4) (more : ∀ s, Checks P s q) :
    Checks P s (Tree.softStore t f q) := by
  refine allBatch ?_ (fun _ => bar (more _)) _
  intro a ha _ rest s
  refine single (Clean.shared fun v hv => Safe.shared ?_) (rest _)
  have := Soft.peer_lt hw
  unfold Soft.exchange ln
  omega

private theorem exchange {next : (Nat → Nat) → Tree} (hw : wp t < 4) (hj : j < tiles k r)
    (vis : ∀ s x, Lane t r I s x → P s none x)
    (more : ∀ f, Checks P (.reset (masksDone t (I+j))) (next f)) :
    Checks P s (Tree.exchangeScores t (I+j) next) := by
  refine bar (wait (by omega) (wait (by omega) (fence ?_)))
  unfold Tree.scoreBlocks
  split <;>
    exact tcRead (fun _ e => vis _ _ (.score hj (by decide : 0 < 2) e)) fun _ _ =>
      tcRead (fun _ e => vis _ _ (.score hj (by decide : 1 < 2) e)) fun _ _ =>
      tcWait (fence (arrive (by decide) (read4 (by unfold Soft.maskAt; omega)
        fun _ _ => scoreStore hw fun _ => combine hw more)))

private theorem center {next : Nat → Nat → Nat → Bool → Tree}
    (more : ∀ a b c d, Checks P s (next a b c d)) :
    Checks P s (Tree.softCenter t x y z next) := by
  refine bar (read4 (by omega) fun _ _ => remember fun _ => vote fun _ => ?_)
  split
  · exact remember fun _ => more _ _ _ _
  · exact more _ _ _ _

theorem compute {next : Nat → Nat → Nat → Tree} (hw : wp t < 4) (hj : j < tiles k r)
    (vis : ∀ s x, Lane t r I s x → P s none x)
    (more : ∀ a b c w g v, Checks P (Cursor.reset (masksDone t (I+j))).store
      (Tree.handoff t (I+j) j w g v (next a b c))) :
    Checks P s (Tree.softTile t r (I+j) j x y z next) :=
  exchange hw hj vis fun _ => param (remember fun _ =>
    single (Clean.shared fun _ _ => Safe.shared (by omega))
      (center fun _ _ _ _ => remember fun _ => more _ _ _ _ _ _))

end Lachesis.SparseAttention.Memory.Checks
#print axioms Lachesis.SparseAttention.Memory.Checks.compute
