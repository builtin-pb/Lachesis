import Kernels.SparseAttention.SharedOBar
import Kernels.SparseAttention.SharedOScratch

/-! # Pair turns on the two TMEM blocks and the exchange -/

namespace Lachesis.SparseAttention.Memory.Panel.Checks
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {x y z j i w a r m p I pc : Nat} {q : Tree} {s : Frame} {b : Bool}
    {next : Told → Pick → Tree} {f : Nat → Nat}

theorem complete (more : Checks H t s q) : Checks H t s (Tree.tcWait t pc b q) :=
  meeting (by simp [Named.arrival]) (fun _ _ => more)

theorem vote {g : Bool → Tree} (more : ∀ x, Checks H t s (g x)) :
    Checks H t s (Tree.vote t pc b g) := meeting (by simp) (fun _ _ => more _)

theorem load {xs : List Loc} {check : Told → Pick → Prop}
    (more : ∀ u v, Checks H t s (next u v)) :
    Checks H t s (.ask (Tree.tcRead t pc i xs check) next) :=
  transfer (by nofun : AsyncOp.tcLd ≠ .bulkGroup) more

theorem write {xs : List Loc} {vs : List Nat} (more : Checks H t s q) :
    Checks H t s (Tree.tcStore t pc i xs vs q) :=
  transfer (by nofun : AsyncOp.tcSt ≠ .bulkGroup) (fun _ _ => more)

theorem batchLoop {g : Nat → Tree → Tree}
    (step : ∀ i < m, ∀ q, Checks H t s q → Checks H t s (g i q))
    (more : Checks H t s q) : Checks H t s ((List.range m).foldr g q) :=
  loop (frame := fun _ => s) step more

private theorem combine {g : (Nat → Nat) → Tree}
    (even : x%2 = 0)
    (more : ∀ a, Checks H t (base x y) (g a)) :
    Checks H t (base x y) (Tree.softAdd t i f g) := by
  iterate 8 refine halves (by decide) even fun _ _ => ?_
  exact remember fun _ => arrive rfl rfl (.inl rfl) (more _)

private theorem scores (odd : x%2 = 1) (more : Checks H t (base (x+1) y) q) :
    Checks H t (base x y) (Tree.softStore t f q) := by
  refine batchLoop ?_ (pair more)
  intro j hj _ tail
  exact scratch (a := .score j) (fun _ u => .score hj u)
    (by unfold Soft.exchange; omega) odd tail

private theorem mask {g : Nat → Tree} (hw : wp t < 4)
    (more : ∀ a, Checks H t (base x y) (g a)) :
    Checks H t (base x y) (Tree.maskLoad t i g) := by
  refine complete (fence (arrive rfl rfl (.inl rfl) (read ?_ (fun _ _ => more _))))
  intro l h c z peer hit
  obtain rfl := List.mem_singleton.mp h
  obtain ⟨u,hu,eq⟩ := List.mem_map.mp hit
  have := List.mem_range.mp hu
  have pos := (Loc.byte.inj eq).2.2
  unfold Soft.PeerByte at peer
  unfold Soft.maskAt at pos
  omega

theorem exchange {g : (Nat → Nat) → Tree}
    (hw : wp t < 4)
    (more : ∀ a, Checks H t (base (2*i+2) y) (g a)) :
    Checks H t (base (2*i) y) (Tree.exchangeScores t i g) := by
  refine pair (wait rfl (wait rfl (fence ?_)))
  unfold Tree.scoreBlocks
  split <;> exact load fun _ _ => load fun _ _ =>
    mask hw fun _ => scores (by omega) (combine (by omega) more)

end Lachesis.SparseAttention.Memory.Panel.Checks
#print axioms Lachesis.SparseAttention.Memory.Panel.Checks.exchange
