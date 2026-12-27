import Kernels.SparseAttention.ScaleStrip
import Kernels.SparseAttention.SoftPublish

/-! # Continuing the accumulator

Only a later tile can have a PV product to rescale. All 256 entries
of a lane are multiplied by the same factor on the moving path. The
nonmoving path does not even load them. -/

namespace Lachesis.SparseAttention
open Front Lachesis.Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

namespace Tree

def rescale (t : Thread k) (a : Nat) (q : Tree) : Tree :=
  fence .tcAfter <| (List.range 8).foldr (fun u => strip t a u) (fence .tcBefore q)

def continuePV (t : Thread k) (j a : Nat) (moves : Bool) (q : Tree) : Tree :=
  if j ≠ 0 ∧ moves then rescale t a q else q

end Tree

namespace Walk
variable {n m a j : Nat} {moves : Bool} {b : Regs} {q : Tree}
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private theorem duplicate (a : Nat) :
    let z := bits (cat 32 a a) 0 32
    AluOp.apply (.pack 32) [z,z] = cat 32 a a := by
  intro z
  have eq : z = a % 2^32 := by unfold z bits cat; omega
  change cat 32 z z = _
  simp only [eq,cat,Nat.mod_mod]

theorem rescale (h : Setup k d) (hw : wp t < 4)
    (vec : b.lookup 82 = some (2097152*wp t)) (factor : b.lookup 540 = some a)
    (live : ∀ x v, b.lookup x = some v → x < 697)
    (cont : Walk (env k d t) n 1106 (m+32) b q) :
    Walk (env k d t) (n+429) 677 m b (Tree.rescale t a q) := by
  have T := h.ofText t
  refine fence h rfl rfl ?_
  refine Go.alu T rfl rfl (ns := [a,a]) (by simp [vals,opd,factor]) rfl rfl (w := cat 32 a a) rfl ?_
  refine Go.unpack T rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (duplicate a) ?_
  let bs := (700,cat 32 a a)::(699,bits (cat 32 a a) 32 32)::
    (698,bits (cat 32 a a) 0 32)::(697,cat 32 a a)::b
  have lo : ∀ x v, bs.lookup x = some v → x < 701 :=
    under (bound := 701) (front := bs.take 4) (b := b) rfl (fun x v h => (live x v h).trans (by decide))
  have hv : bs.lookup 82 = some (2097152*wp t) := vec
  refine strip h hw (u := 0) (by decide) hv rfl (fun x v hx => Nat.le_of_lt_succ (lo x v hx)) ?_
  refine strip h hw (u := 1) (by decide) hv rfl (fun x v hx => Nat.le_of_lt_succ (lo x v hx)) ?_
  refine strip h hw (u := 2) (by decide) hv rfl (fun x v hx => Nat.le_of_lt_succ (lo x v hx)) ?_
  refine strip h hw (u := 3) (by decide) hv rfl (fun x v hx => Nat.le_of_lt_succ (lo x v hx)) ?_
  refine strip h hw (u := 4) (by decide) hv rfl (fun x v hx => Nat.le_of_lt_succ (lo x v hx)) ?_
  refine strip h hw (u := 5) (by decide) hv rfl (fun x v hx => Nat.le_of_lt_succ (lo x v hx)) ?_
  refine strip h hw (u := 6) (by decide) hv rfl (fun x v hx => Nat.le_of_lt_succ (lo x v hx)) ?_
  refine strip h hw (u := 7) (by decide) hv rfl (fun x v hx => Nat.le_of_lt_succ (lo x v hx)) ?_
  refine fence h rfl rfl ?_
  exact carry (keep := []) 4 cont live rfl rfl trivial

private theorem skip (hj : j < 2^32) (moves : Bool) :
    let z := AluOp.apply (.setp .eq 32 false) [j,0]
    AluOp.apply (.or 1) [z,(!moves).toNat] = if j ≠ 0 ∧ moves then 0 else 1 := by
  simp only [a_eq, Nat.mod_eq_of_lt hj]
  by_cases eq : j = 0
  · subst j; cases moves <;> rfl
  · rw [show ind (j = 0 % 2^32) = 0 from ind_zero eq]
    cases moves <;> simp [eq] <;> rfl

theorem continuePV (h : Setup k d) (hw : wp t < 4) (hj : j < 2^32)
    (vec : b.lookup 82 = some (2097152*wp t)) (factor : b.lookup 540 = some a)
    (step : b.lookup 116 = some j) (flag : b.lookup 541 = some (!moves).toNat)
    (live : ∀ x v, b.lookup x = some v → x < 682)
    (cont : ∀ m', Walk (env k d t) n 1106 m' b q) :
    Walk (env k d t) (n+432) 674 m b (Tree.continuePV t j a moves q) := by
  have T := h.ofText t
  refine Go.alu T rfl rfl (ns := [j,0]) (by simp [vals,opd,step]) rfl rfl rfl ?_
  refine Go.alu T rfl rfl (valsPair rfl (v := (!moves).toNat) flag) rfl rfl (skip hj moves) ?_
  unfold Tree.continuePV
  split
  · next =>
    refine Go.past T rfl rfl rfl rfl ?_
    have lo : ∀ x v, b.lookup x = some v → x < 697 := fun x v hv =>
      (live x v hv).trans (by decide)
    exact carry (keep := []) 2 (rescale h hw vec factor lo (cont _)) live rfl rfl trivial
  · next =>
    refine Go.taken T rfl rfl rfl (show 1 ≠ 0 by decide) ?_
    exact carry (keep := []) 2 ((cont _).mono (by omega)) live rfl rfl trivial

end Walk
end Lachesis.SparseAttention
