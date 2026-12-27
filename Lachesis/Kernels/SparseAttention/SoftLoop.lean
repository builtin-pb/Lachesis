import Kernels.SparseAttention.SoftTile
import Kernels.SparseAttention.SoftFinish
import Kernels.SparseAttention.Output

/-! # From the initial finite centre to the row stores -/

namespace Lachesis.SparseAttention
open Front Lachesis.Flow Soft
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

namespace Tree

def softTiles (t : Thread k) (r : Nat) (last : Nat → Nat → Nat → Tree) :
    Nat → Nat → Nat → Nat → Nat → Nat → Tree
  | _,_,0,x,y,z => last x y z
  | i,j,s+1,x,y,z => softTile t r i j x y z (softTiles t r last (i+1) (j+1) s)

def softRow (t : Thread k) (r p I : Nat) (q : Tree) : Tree :=
  softCount t r p <|
    softTiles t r (fun x y z =>
      softFinish t r p x y z fun live a =>
        output t r (I+tiles k r-1) live a q)
      I 0 (tiles k r) negInf 0 0xf149f2ca

end Tree

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option pp.maxSteps 190

namespace Walk
variable {m n r p i j s x y z I : Nat} {q : Tree}

theorem softTiles (h : Setup k d) {last : Nat → Nat → Nat → Tree}
    (hw : wp t < 4) (hr : r < rows k)
    (hi : i+s < 2^28) (hj : j+s = tiles k r) (hj' : j ≤ i) (hs : 0 < s)
    (cont : ∀ x' y' z' m', Walk (env k d t) n 1114 m'
      (finalRegs t r p (i+s-1) x' y' z') (last x' y' z')) :
    Walk (env k d t) (n+936*s) 174 m (loop t r p i j x y z)
      (Tree.softTiles t r last i j s x y z) := by
  have T := h.ofText t
  have nt := h.tiles_le hr
  induction s generalizing i j x y z m with
  | zero => omega
  | succ s ih =>
    rw [Tree.softTiles,Nat.mul_succ,← Nat.add_assoc]
    refine softTile h hw (by omega) hj' fun x' y' z' m' => ?_
    refine Go.alu T rfl rfl rfl rfl rfl (w := i+1) (by rw [a_add,Nat.mod_eq_of_lt (by omega)]) ?_
    refine Go.alu T rfl rfl rfl rfl rfl (w := j+1) (by rw [a_add,Nat.mod_eq_of_lt (by omega)]) ?_
    refine Go.alu T rfl rfl rfl rfl rfl (a_ne (j+1) (tiles k r)) ?_
    by_cases done : s = 0
    · subst s
      refine Go.past T rfl rfl rfl (by unfold ind; split <;> omega) ?_
      rw [Tree.softTiles]
      have go := cont x' y' z' m'
      rw [show i+1-1 = i by omega] at go
      refine Go.sel ?_ go
      repeat' first | refine And.intro rfl ?_ | exact True.intro
    · refine Go.taken T rfl rfl rfl (by rw [ind_ne]; omega) ?_
      refine Go.sel ?_ (ih (m := m') (i := i+1) (j := j+1) (x := x') (y := y') (z := z')
        (by omega) (by omega) (by omega) (by omega) ?_)
      · repeat' first | refine And.intro rfl ?_ | exact True.intro
      · rw [show i+1+s = i+s.succ by omega]; exact cont

theorem softRow (h : Setup k d) (hw : wp t < 4) (hr : r < rows k) (hi : I+tiles k r < 2^28)
    (cont : ∀ m', Walk (env k d t) n 2129 m' (row t r p (I+tiles k r)) q) :
    Walk (env k d t) (n+30988) 151 m (row t r p I) (Tree.softRow t r p I q) := by
  have nt := h.tiles_le hr
  have lo := two_le_tiles k r
  refine softCount h hr ?_
  refine Go.mono (softTiles h hw hr hi (Nat.zero_add _) (Nat.zero_le _) (by omega)
    (n := n+927+88) ?_) (by omega)
  intro x' y' z' m'
  refine softFinish h hw hr (by omega) fun live a ha => ?_
  refine output h hw hr ha (low rfl) ?_ ?_
  · repeat' first | refine And.intro rfl ?_ | exact True.intro
  · rw [show I+tiles k r-1+1 = I+tiles k r by omega]; exact cont _

end Walk
end Lachesis.SparseAttention
