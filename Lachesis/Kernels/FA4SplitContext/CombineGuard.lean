import Kernels.FA4SplitContext.CombineRequest
import Kernels.FA4SplitContext.CombineUpdate

/-! # Every visit, including one whose multiplier is zero

Weight, optional copy, commit, wait, then the optional vector read.
No guard of the latter can justify an out-of-range prefetch.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare

def predicatePC (j : Fin 5) := if j.val = 4 then 524 else (site j).close+2

def passing {L : Type} (B : Inputs L) (c : Call) (t sh r h visits : Nat) (j : Fin 5) (k x y : Nat) : Regs :=
  (if j.val = 4 then [(470,4096*(k%4))] else []) ++ tested B c t sh r h visits j k x y

variable {L : Type} {e : Env Reg L} {n m W : Nat} {tail : List (Entry L)}
  {B : Inputs L} {c : Call} {t sh d r h visits k x y : Nat}
  (V : Ready e c t sh d r h visits B) (code : OfText e combine.line 567 W)

private theorem dup_zero (w : Nat) :
    (AluOp.or 1).apply [0,skipPair w] = skipPair w := by
  have : skipPair w = 0 ∨ skipPair w = 1 := by
    unfold skipPair
    simp only [AluOp.apply]
    split <;> simp
  rcases this with h | h <;> rw [h] <;> rfl

include V code

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem test_weight (j : Fin 5) (live : visit j k < visits)
    (aligned : j.val < 4 → k%4 = 0) (prior : Accum B (visit j k) x y)
    (next : ∀ a b, Accum B (visit j k+1) a b →
      Walk e n ((site j).load+6) m (after c t sh r h visits j k a b) tail) :
    Walk e (n+10) (predicatePC j) m (passing B c t sh r h visits j k x y)
      (consume B j (visit j k) ++ tail) := by
  let wt := B.weight (visit j k)
  have miss (skip : skipPair wt ≠ 0) : Accum B (visit j k+1) x y := by
    rw [Accum,if_neg skip]
    exact prior
  have take := update V code (n:=n) j live aligned (x:=x) (y:=y) (m:=m) (tail:=tail)
  have fit : sh+16*t+4096*(k%4) < 2^32 := by
    have := V.thread
    have := V.room
    omega
  fin_cases j
  all_goals
    refine Go.alu (ns:=[wt,0]) (w:=skipPair wt) code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu code rfl rfl rfl rfl rfl (dup_zero wt) ?_
    refine Go.bra (w:=skipPair wt) code rfl rfl rfl ?_ ?_
    · intro skip
      rw [consume,if_neg skip,List.nil_append]
      refine Go.mono (Go.sel ?_ (next x y (miss skip))) (by omega)
      repeat' first | exact trivial | refine ⟨rfl,?_⟩
    · intro go
      first
      | refine Go.mono (Go.sel ?_ (take go prior next)) (by omega)
      | refine Go.alu (ns:=[sh+16*t,4096*(k%4)]) (w:=sh+16*t+4096*(k%4)) code
          rfl rfl rfl rfl rfl ((a_add ..).trans (Nat.mod_eq_of_lt fit)) (Go.sel ?_ (take go prior next))
      repeat' first | exact trivial | refine ⟨rfl,?_⟩

set_option maxHeartbeats 1400000 in
private theorem issue_wait (j : Fin 5)
    (next : Walk e n (predicatePC j) m (passing B c t sh r h visits j k x y) tail) :
    Walk e (n+3) (site j).close m (tested B c t sh r h visits j k x y)
      (commit (site j).close :: drain ((site j).close+1) 3 :: tail) := by
  fin_cases j
  all_goals
    refine close_group code rfl rfl ?_
    refine wait_group code rfl rfl ?_
    first
    | exact Go.mono next (by omega)
    | refine Go.alu (ns:=[k%4,12]) (w:=4096*(k%4)) code rfl rfl rfl rfl rfl ?_ next
      rw [a_shl (P:=4096) (by decide),Nat.mod_eq_of_lt (by omega),Nat.mul_comm]

theorem iteration (j : Fin 5) (live : visit j k < visits)
    (aligned : j.val < 4 → k%4 = 0) (last : j.val = 4 → 4*(visits/4) ≤ k)
    (prior : Accum B (visit j k) x y)
    (next : ∀ a b, Accum B (visit j k+1) a b →
      Walk e n ((site j).load+6) m (after c t sh r h visits j k a b) tail) :
    Walk e (n+33) (site j).start m (before c t sh r h visits j k x y)
      (body B j (visit j k) visits ++ tail) := by
  simp only [body,List.cons_append,List.append_assoc]
  refine get_weight (n:=n+23) V code j live ?_
  refine request_vector (n:=n+14) V code j live aligned last ?_
  refine test_head (n:=n+13) V code j ?_
  refine issue_wait (n:=n+10) V code j ?_
  exact test_weight V code j live aligned prior next

end Lachesis.FA4SplitContext.Combine
