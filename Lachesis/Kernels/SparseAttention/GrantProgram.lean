import Kernels.SparseAttention.GrantOpening
import Kernels.SparseAttention.GrantTiles
import Kernels.SparseAttention.GrantOutputs
import Kernels.SparseAttention.HangRoute

/-! # The common number of barrier 8 passages on a CTA route -/

namespace Lachesis.SparseAttention.Grant
open Front

def rounds (k : KLaunch) (zs : List Progress.Job) : Nat :=
  zs.foldr (fun z n => n+5+tiles k z.r) 0

namespace Checks

variable {k : KLaunch} {t : Thread k} {q : Tree} {n p r x y z I : Nat}

private theorem stats (more : Checks t.1 n .clean q) :
    Checks t.1 n .clean (Tree.softStats t r x z q) := by
  simp only [Tree.softStats]
  refine remember fun _ => ?_
  exact param (store (param (store more)))

private theorem reciprocal {next : Bool → Nat → Tree}
    (more : ∀ l a, Checks t.1 n .clean (next l a)) :
    Checks t.1 n .clean (Tree.softReciprocal t x y next) :=
  param (remember fun _ => vote fun _ => more _ _)

private theorem terminal {next : Bool → Nat → Tree}
    (more : ∀ l a, Checks t.1 n .clean (next l a)) :
    Checks t.1 (n+1) .clean (Tree.softFinish t r p x y z next) := by
  refine wait (store (bar (fun _ => rfl) (read fun _ _ => remember fun _ => param ?_)))
  by_cases hl : t.2.val < 64
  · rw [ite_eq_left hl]
    exact remember fun _ => stats (reciprocal more)
  · rw [ite_eq_right hl]
    exact reciprocal more

private theorem count {c : Nat} (more : Checks c n .clean q) :
    Checks c n .clean (Tree.length k r q) := by
  refine idle (fun h => (h rfl).elim) ?_ (fun _ _ => more)
  rintro _ _ _ _ rfl
  refine .short rfl ?_
  rintro _ ⟨l,h⟩
  cases l <;> cases h

private theorem row (more : Checks t.1 n .clean q) :
    Checks t.1 (n+5+tiles k r) .clean (Tree.softRow t r p I q) :=
  param (count (drain (arrive
    (tilesLoop (n := n+5) (by omega) fun _ _ _ => terminal fun _ _ => output more))))

theorem program {xs : List Nat} (hw : wp t < 4) :
    Checks t.1 (rounds k (Progress.route k t.1 0 0 xs)) .clean (Tree.program t xs) := by
  refine prologue ?_
  rw [Tree.dispatch,ite_eq_left hw]
  refine param ?_
  suffices ∀ r p I, Checks t.1 (rounds k (Progress.route k r p I xs)) .clean
      (Tree.softRows t r p I xs) from this _ _ _
  induction xs with
  | nil => exact fun _ _ _ => softExit
  | cons raw xs ih =>
    intro r p I
    rw [Tree.softRows,Progress.route,rounds,List.foldr_cons]
    exact row (wait (read fun _ _ => arrive (ih _ _ _)))

end Checks
end Lachesis.SparseAttention.Grant
#print axioms Lachesis.SparseAttention.Grant.Checks.program
