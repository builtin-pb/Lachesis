import Kernels.SparseAttention.BankMeet
import Kernels.SparseAttention.SoftTile
import Kernels.SparseAttention.SoftBytes

/-! # The exchange arrays and scalar scratch -/

namespace Lachesis.SparseAttention.Bank
open Front

variable {boot : Prop} {k : KLaunch} {runs : Thread k → List Rec} {t : Thread k} {q : Tree}
    {w x n c r a i j y z : Nat} {f : Nat → Nat}

theorem Clean.cells : Clean ((List.range n).map fun j => Loc.cell c r (a+j)) := by
  intro l hl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  exact Safe.other (by intro _ _; unfold sm; nofun)

namespace Checks

theorem peer (hw : wp t < 4) (h : ∀ u < w, Soft.PeerByte (a+u)) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.store w [smBytesAt t.1 a w] [x] q) := by
  refine record ?_ more
  intro v
  refine .soft hw ?_
  intro l hl b p eq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  exact (Loc.byte.inj eq).2.2 ▸ h _ (List.mem_range.mp hj)

theorem scoreStore (hw : wp t < 4) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.softStore t f q) :=
  batch (fun _ hi _ rest => peer hw (fun _ hu => .inl (Soft.exchange_range hw hi hu)) rest)
    (bar more)

theorem scalar (hw : wp t < 4) (base : a = 229664 ∨ a = 230176) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.store 4 [smBytesAt t.1 (a+4*t.2.val) 4] [x] q) :=
  peer hw (fun _ hu => .inr (Soft.scalar_range hw base hu)) more

theorem read4 {next : Told → Pick → Tree} (hw : wp t < 4) (h : 229376 ≤ a ∧ a+4 ≤ 229400 ∨ 229664 ≤ a ∧ a+4 ≤ 230688)
    (more : ∀ u v, Checks boot runs t (next u v)) :
    Checks boot runs t (.ask (Tree.read [smBytesAt t.1 a 4] (fun _ _ => True)) next) := by
  refine bare rfl ?_ more
  rintro m u v _ rfl
  refine .fetch hw ?_
  intro fp hfp l hl
  obtain rfl := List.mem_singleton.mp hfp
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
  rw [List.mem_range] at hu
  exact ⟨_,rfl,by unfold Slot Soft.PeerByte Mask; omega⟩

private theorem halves {next : Nat → Nat → Tree} (hw : wp t < 4) (hj : j < 8)
    (more : ∀ a b, Checks boot runs t (next a b)) : Checks boot runs t (Tree.softRead t j next) := by
  refine bare rfl ?_ (fun _ _ => more _ _)
  rintro m u v _ rfl
  refine .fetch hw ?_
  intro fp hfp l hl
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hfp
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
  rw [List.mem_range] at hu hv
  exact ⟨_,rfl,.inl (.inl (by unfold Soft.exchange ln; omega))⟩

private theorem combine {next : (Nat → Nat) → Tree} (hw : wp t < 4)
    (more : ∀ a, Checks boot runs t (next a)) : Checks boot runs t (Tree.softAdd t i f next) := by
  iterate 8 refine halves hw (by decide) fun _ _ => ?_
  exact remember fun _ => plain (by unfold Word; omega)
    (by unfold pledge; split_ifs <;> omega) (more _)

theorem exchange {next : (Nat → Nat) → Tree} (hw : wp t < 4)
    (more : ∀ a, Checks boot runs t (next a)) : Checks boot runs t (Tree.exchangeScores t i next) := by
  refine bar (wait (by unfold Word; omega) (wait (by unfold Word; omega) (fence ?_)))
  unfold Tree.scoreBlocks
  split <;> refine tcRead Clean.cells fun _ _ => tcRead Clean.cells fun _ _ =>
    tcWait (fence (plain (by unfold Word; decide) rfl
      (read4 hw (by unfold Soft.maskAt; omega) fun _ _ => scoreStore hw (combine hw more))))

theorem peak {next : Nat → Tree} (hw : wp t < 4) (more : ∀ a, Checks boot runs t (next a)) :
    Checks boot runs t (Tree.softPeak t f next) :=
  param (remember fun _ => scalar hw (.inl rfl) (more _))

theorem center {next : Nat → Nat → Nat → Bool → Tree} (hw : wp t < 4)
    (more : ∀ a b c d, Checks boot runs t (next a b c d)) :
    Checks boot runs t (Tree.softCenter t x y z next) := by
  have := Walk.other_ok hw
  refine bar (read4 hw (by omega) fun _ _ => remember fun _ => vote fun _ => ?_)
  split
  · exact remember fun _ => more _ _ _ _
  · exact more _ _ _ _

end Checks
end Lachesis.SparseAttention.Bank
#print axioms Lachesis.SparseAttention.Bank.Checks.exchange
