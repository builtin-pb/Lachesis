import Kernels.SparseAttention.MmaTurn
import Kernels.SparseAttention.MmaQuery

/-! # The drain turn

On reaching the response, the old value in register 2821 is exactly
the first index of the next row. PC 2824 restores it to 2735. -/

namespace Lachesis.SparseAttention
open Front Flow SparseAttention.Mma

def Tree.turns (c p : Nat) (q : Tree) : Nat → Nat → Nat → Tree
  | i,j,0 => products c i j q
  | i,j,z+1 => scores c p i j <| products c i j <| turns c p q (i+1) (j+1) z

namespace Walk
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m p i j N z : Nat} {q : Tree}

set_option maxRecDepth 4096

private theorem advance (h : Setup k d) (hi : i < 2^28) (hj : j ≤ N) (hN : N ≤ 32)
    (cont : if j = N then
        Walk (env k d t) n 2809 m ((2736,p%2)::(2821,i)::base k) q
      else Walk (env k d t) n 2598 m (loopRegs k p (i+1) (j+1) N) q) :
    Walk (env k d t) (n+5) 2804 m (turn k p i j N) q := by
  have T := h.ofText t
  refine Go.alu T rfl rfl rfl rfl rfl (w := i+1) (by rw [a_add,Nat.mod_eq_of_lt (by omega)]) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := j+1) (by rw [a_add,Nat.mod_eq_of_lt (by omega)]) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (a_ne j N) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  split at cont
  · next eq =>
    refine Go.past T rfl rfl rfl (by simp [ind,eq]) ?_
    refine Go.sel ?_ cont; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  next ne =>
    refine Go.taken T rfl rfl rfl (by rw [ind_ne]; omega) ?_
    refine Go.sel ?_ cont; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem turns (h : Setup k d) (hi : i+z < 2^28) (hj : j+z = N) (hN : N ≤ 32) (hji : j ≤ i)
    (cont : Walk (env k d t) n 2809 m ((2736,p%2)::(2821,i+z)::base k) q) :
    Walk (env k d t) (n+69+211*z) 2598 m (loopRegs k p i j N)
      (Tree.turns t.1 p q i j z) := by
  have T := h.ofText t
  induction z generalizing i j with
  | zero =>
    rw [Tree.turns,Nat.mul_zero,Nat.add_zero]
    refine Go.alu T rfl rfl rfl rfl rfl (w := i) rfl ?_
    refine Go.alu T rfl rfl rfl rfl rfl (a_geu j N) ?_
    refine Go.taken T rfl rfl rfl (by rw [ind_ne]; omega) ?_
    refine Go.sel ?_ (products h (i := i) (j := j) (N := N) (p := p)
      (by omega) (by omega) hji (advance h (by omega) (by omega) hN ?_))
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    · rw [ite_eq_left (by omega)]; exact cont
  | succ z ih =>
    have step := ih (i := i+1) (j := j+1) (by omega) (by omega) (by omega)
      (by rw [show i+1+z = i+z.succ by omega]; exact cont)
    rw [Tree.turns,Nat.mul_succ,← Nat.add_assoc]
    refine Go.alu T rfl rfl rfl rfl rfl (w := i) rfl ?_
    refine Go.alu T rfl rfl rfl rfl rfl (a_geu j N) ?_
    refine Go.past T rfl rfl rfl (by unfold ind; split <;> omega) ?_
    refine Go.sel ?_ (scores h (i := i) (j := j) (N := N) (p := p)
      (by omega) (by omega) (products h (by omega) (by omega) hji
        (advance h (by omega) (by omega) hN ?_)))
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    · rw [ite_eq_right (by omega)]; exact step

end Walk
end Lachesis.SparseAttention
