import Kernels.SparseAttention.SharedOTile

/-! # One extra four-warp turn after the last tile, for sums -/

namespace Lachesis.SparseAttention.Memory.Panel.Checks
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {x y z j i w a r m p I pc : Nat} {q : Tree} {s : Frame} {b : Bool}
    {next : Told → Pick → Tree} {f : Nat → Nat}

private theorem host (tail : Checks H t (base x y) q) :
    Checks H t (base x y) (Tree.store 4 (wordsAt k a 4 1) [z] q) := by
  refine store (by simp [wordsAt]) ?_ tail
  intro c o peer xs hx hit
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,_,eq⟩ := List.mem_map.mp hit
  unfold Box.hostAt at eq
  cases haveLoc : k.allocLoc 1 (a+u*4+v) with
  | none =>
    rw [haveLoc] at eq
    have := (Loc.byte.inj eq).2.2
    unfold Soft.PeerByte at peer
    omega
  | some l =>
    obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap haveLoc
    rw [haveLoc] at eq
    cases eq

private theorem stats (more : Checks H t (base i j) q) :
    Checks H t (base i j) (Tree.softStats t r x z q) := by
  unfold Tree.softStats
  exact remember fun _ => param (host (param (host more)))

private theorem reciprocal {g : Bool → Nat → Tree}
    (more : ∀ l a, Checks H t s (g l a)) : Checks H t s (Tree.softReciprocal t x y g) :=
  param (remember fun _ => vote fun _ => more _ _)

theorem terminal {g : Bool → Nat → Tree}
    (more : ∀ l a, Checks H t (base (2*i) (i+5*p+1)) (g l a)) :
    Checks H t (base (2*i) (i+5*p)) (Tree.softFinish t r p x y z g) := by
  refine wait rfl (scratch (a := .scalar 230176) (fun _ h => .scalar (.inr rfl) h)
    (by omega) (by change ((2*i)/2+0)%5=(i+5*p)%5; omega)
    (full (scalarRead (.inr rfl) (by simp; omega) (fun _ _ => remember fun _ => param ?_))))
  by_cases hl : t.2.val < 64
  · rw [ite_eq_left hl]
    exact remember fun _ => stats (reciprocal more)
  · rw [ite_eq_right hl]
    exact reciprocal more

theorem tilesLoop {g : Nat → Nat → Nat → Tree}
    (hw : wp t < 4)
    (more : ∀ a b c, Checks H t (base (2*(i+m)) (i+m+5*p)) (g a b c)) :
    Checks H t (base (2*i) (i+5*p)) (Tree.softTiles t r g i j m x y z) := by
  induction m generalizing i j x y z with
  | zero => exact more _ _ _
  | succ m ih =>
    rw [Tree.softTiles]
    refine tile hw fun _ _ _ => ?_
    rw [show 2*i+2=2*(i+1) by omega,show i+5*p+1=i+1+5*p by omega]
    apply ih
    rw [show i+1+m = i+(m+1) by omega]
    exact more

end Lachesis.SparseAttention.Memory.Panel.Checks
#print axioms Lachesis.SparseAttention.Memory.Panel.Checks.terminal
