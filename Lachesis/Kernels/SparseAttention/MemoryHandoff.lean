import Kernels.SparseAttention.MemoryExchange

/-! # P vector stores and the optional accumulator rescaling

After the preceding PV wait, exactly four ordinary stores precede
the eight predicate-controlled load/store pairs. In the first tile,
the preceding mark is instead the mask return, and rescaling is
impossible. -/

namespace Lachesis.SparseAttention.Memory.Checks
open Front

variable {k : KLaunch} {t : Thread k} {P : Sites} {s : Cursor} {q : Tree}
    {r i j I a n x y z : Nat} {f : Nat → Nat}

private theorem publishP (hj : j < tiles k r) (vis : ∀ s x, Lane t r I s x → P s none x)
    (more : Checks P (powerPos t (I+j) j 4) q) :
    Checks P (powerPos t (I+j) j 0) (Tree.publishP t f q) := by
  refine fence (batch (pos := powerPos t (I+j) j) ?_ more)
  intro a ha _ rest
  refine emit rfl (fun _ ev => vis _ _ (.prob hj ha f ev)) ?_ (fun _ _ => rest)
  rintro _ _ _ _ rfl
  unfold powerPos
  split <;> rfl

private theorem rescale (hj : j < tiles k r) (pos : 0 < j)
    (vis : ∀ s x, Lane t r I s x → P s none x)
    (more : ∀ s, Checks P s q) :
    Checks P {scaled (I+j) 0 with seen := false} (Tree.rescale t a q) := by
  refine fence (batch (pos := fun u => scaled (I+j) (2*u)) ?_ (fence (more _)))
  intro u hu _ rest
  refine tcRead (fun _ ev => vis _ _ (.scaleIn hj pos hu ev))
    (fun _ _ => tcWait (remember fun p => ?_))
  refine emit rfl (fun _ ev => vis _ _ (.scaleOut hj pos hu p ev)) ?_ (fun _ _ => tcWait rest)
  rintro _ _ _ _ rfl
  rfl

private theorem handoff {moves : Bool} (hj : j < tiles k r)
    (vis : ∀ s x, Lane t r I s x → P s none x)
    (more : ∀ s, Checks P s q) :
    Checks P (Cursor.reset (masksDone t (I+j))).store
      (Tree.handoff t (I+j) j a moves f q) := by
  have out : ∀ s, Checks P s
      (Tree.fence (.proxy (.sp .shared)) (Tree.arrive t.1 229552 (I+j) t.2 0 q)) :=
    fun _ => fence (arrive (by decide) (more _))
  have cont : Checks P (powerPos t (I+j) j 4) (Tree.continuePV t j a moves
      (Tree.fence (.proxy (.sp .shared)) (Tree.arrive t.1 229552 (I+j) t.2 0 q))) := by
    unfold Tree.continuePV
    split
    · rename_i m
      rw [powerPos,ite_eq_right m.1]
      exact rescale hj (by omega) vis out
    · exact out _
  have pub := publishP (f := f) hj vis cont
  unfold Tree.handoff Tree.previousPV
  unfold powerPos at pub
  split
  · rename_i eq
    rw [ite_eq_left eq] at pub
    exact pub
  · rename_i ne
    rw [ite_eq_right ne] at pub
    exact wait (by omega) pub

theorem tilesLoop {last : Nat → Nat → Nat → Tree}
    (hw : wp t < 4) (lim : j+n = tiles k r)
    (vis : ∀ s x, Lane t r I s x → P s none x)
    (more : ∀ s a b c, Checks P s (last a b c)) :
    Checks P s (Tree.softTiles t r last (I+j) j n x y z) := by
  induction n generalizing j s x y z with
  | zero => exact more _ _ _ _
  | succ n ih =>
    rw [Tree.softTiles]
    exact compute hw (by omega) vis fun _ _ _ _ _ _ =>
      handoff (by omega) vis (fun _ => ih (j := j+1) (by omega))

end Lachesis.SparseAttention.Memory.Checks
#print axioms Lachesis.SparseAttention.Memory.Checks.tilesLoop
