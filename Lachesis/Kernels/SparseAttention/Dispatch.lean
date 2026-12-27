import Kernels.SparseAttention.Prologue
import Kernels.SparseAttention.Gather
import Kernels.SparseAttention.Mma
import Kernels.SparseAttention.CancelDispatch
import Kernels.SparseAttention.Rotary

/-! # The four-warp groups and their continuations -/

namespace Lachesis.SparseAttention
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {xs : List Nat} {m n : Nat}

namespace Tree

def producers (t : Thread k) (xs : List Nat) : Tree :=
  if wp t = 9 then warpNine t xs else if wp t = 8 then issuer t xs else rotary t xs

def dispatch (t : Thread k) (xs : List Nat) (soft : Tree) : Tree :=
  if wp t < 4 then soft else if wp t < 8 then g t xs else producers t xs

end Tree

namespace Walk

set_option maxHeartbeats 600000

theorem producers (h : Setup k d) (jobs : Jobs k t.1 xs)
    (budget : 32*xs.length < 2^28) (hw : 8 ≤ wp t) :
    Walk (env k d t) (6969*xs.length+70) 2423 m (common t) (Tree.producers t xs) := by
  have T := h.ofText t
  have bound := h.warp t
  refine Go.alu T rfl rfl rfl rfl rfl (a_eq (wp t) 9) ?_
  unfold Tree.producers
  split
  · refine Go.taken T rfl rfl rfl (by rw [ind_ne]; omega) ?_
    refine Go.sel ?_ ((warpNine h jobs budget).mono (by omega))
    repeat' first | refine And.intro rfl ?_ | exact True.intro
  refine Go.past T rfl rfl rfl (by unfold ind; split <;> omega) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (a_ne (wp t) 8) ?_
  split
  · next eq =>
    refine Go.past T rfl rfl rfl (by unfold ind; split <;> omega) ?_
    refine Go.sel ?_ ((issuer h jobs eq budget).mono (by omega))
    repeat' first | refine And.intro rfl ?_ | exact True.intro
  · refine Go.taken T rfl rfl rfl (by rw [ind_ne]; omega) ?_
    have ht : 320 ≤ t.2.val := by unfold wp at *; omega
    refine Go.sel ?_ ((rotary h jobs ht budget).mono (by omega))
    repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem dispatch (h : Setup k d) (jobs : Jobs k t.1 xs)
    (budget : 32*xs.length < 2^28) {soft : Tree}
    (active : wp t < 4 → Walk (env k d t) n 130 m (common t) soft) :
    Walk (env k d t) (n+6969*xs.length+74) 126 m (common t) (Tree.dispatch t xs soft) := by
  have T := h.ofText t
  have ht := h.thread t
  have h1 : t.2.val/128 = 1 ↔ 4 ≤ wp t ∧ wp t < 8 := by unfold wp; omega
  have h0 : t.2.val/128 = 0 ↔ wp t < 4 := by unfold wp; omega
  unfold Tree.dispatch
  refine Go.alu T rfl rfl rfl rfl rfl (a_eq (t.2.val/128) 1) ?_
  by_cases g : 4 ≤ wp t ∧ wp t < 8
  · rw [ite_eq_right (by omega),ite_eq_left g.2]
    refine Go.taken T rfl rfl rfl (by rw [ind_ne]; omega) ?_
    refine Go.sel ?_ ((Walk.g h g jobs budget).mono (by omega))
    repeat' first | refine And.intro rfl ?_ | exact True.intro
  refine Go.past T rfl rfl rfl (by unfold ind; split <;> omega) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (a_ne (t.2.val/128) 0) ?_
  split
  · next hw =>
    refine Go.past T rfl rfl rfl (by unfold ind; split <;> omega) ?_
    refine Go.sel ?_ ((active hw).mono (by omega))
    repeat' first | refine And.intro rfl ?_ | exact True.intro
  · rw [ite_eq_right (by omega)]
    refine Go.taken T rfl rfl rfl (by rw [ind_ne]; omega) ?_
    refine Go.sel ?_ ((producers h jobs budget (by omega)).mono (by omega))
    repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem program (h : Setup k d) (jobs : Jobs k t.1 xs)
    (budget : 32*xs.length < 2^28) {soft : Tree}
    (active : wp t < 4 → Walk (env k d t) n 130 (initialMeetings t) (common t) soft) :
    Tree.Follows (env k d t) (n+6969*xs.length+200) (env k d t).start
      (Tree.prologue t (Tree.dispatch t xs soft)) :=
  prologue h (dispatch h jobs budget active) _ (h.start t)

#print axioms program
end Walk
end Lachesis.SparseAttention
