import Kernels.SparseAttention.SafetyMeet
import Kernels.SparseAttention.SoftTile

/-! # The exchange arrays and scalar scratch -/

namespace Lachesis.SparseAttention.Safety
open Front

variable {k : KLaunch} {t : Thread k} {q : Tree}
    {w x n c r a i j y z : Nat} {f : Nat → Nat}

theorem Clean.cells : Clean ((List.range n).map fun j => Loc.cell c r (a+j)) := by
  intro l hl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  nofun

namespace Checks

theorem scoreStore (more : Checks k q) :
    Checks k (Tree.softStore t f q) :=
  batch (fun _ _ _ => store) (bar more)

theorem read4 {next : Told → Pick → Tree}
    (more : ∀ u v, Checks k (next u v)) :
    Checks k (.ask (Tree.read [smBytesAt c a 4] (fun _ _ => True)) next) := by
  refine read ?_ more
  intro fp hfp l hl hb
  obtain rfl := List.mem_singleton.mp hfp
  exact (Clean.shared _ hl hb).elim

private theorem halves {next : Nat → Nat → Tree}
    (more : ∀ a b, Checks k (next a b)) : Checks k (Tree.softRead t j next) := by
  refine read ?_ (fun _ _ => more _ _)
  intro fp hfp l hl hb
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hfp
  exact (Clean.shared _ hl hb).elim

private theorem combine {next : (Nat → Nat) → Tree}
    (more : ∀ a, Checks k (next a)) : Checks k (Tree.softAdd t i f next) := by
  iterate 8 refine halves fun _ _ => ?_
  exact remember fun _ => arrive (more _)

theorem exchange {next : (Nat → Nat) → Tree}
    (more : ∀ a, Checks k (next a)) : Checks k (Tree.exchangeScores t i next) := by
  refine bar (wait (wait (fence ?_)))
  unfold Tree.scoreBlocks
  split <;> refine tcRead Clean.cells fun _ _ => tcRead Clean.cells fun _ _ =>
    tcWait (fence (arrive
      (read4 fun _ _ => scoreStore (combine more))))

theorem peak {next : Nat → Tree} (more : ∀ a, Checks k (next a)) :
    Checks k (Tree.softPeak t f next) :=
  param (remember fun _ => store (more _))

theorem center {next : Nat → Nat → Nat → Bool → Tree}
    (more : ∀ a b c d, Checks k (next a b c d)) :
    Checks k (Tree.softCenter t x y z next) := by
  refine bar (read4 fun _ _ => remember fun _ => vote fun _ => ?_)
  split
  · exact remember fun _ => more _ _ _ _
  · exact more _ _ _ _

end Checks
end Lachesis.SparseAttention.Safety
#print axioms Lachesis.SparseAttention.Safety.Checks.exchange
