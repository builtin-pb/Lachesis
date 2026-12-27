import Kernels.SparseAttention.CancelSchedule
import Kernels.SparseAttention.MaskRole

/-! # Warp nine

Lanes zero through seven make the mask bytes. Lane eight schedules
the rows. The other 23 lanes exit without reading a response. -/

namespace Lachesis.SparseAttention
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {m : Nat} {xs : List Nat}

def Tree.warpNine (t : Thread k) (xs : List Nat) : Tree :=
  if ln t < 8 then maskRole t xs else
  if ln t = 8 then param k 72 8 (scheduler k t.1 t.1 0 xs) else exit

theorem Walk.warpNine (h : Setup k d) (jobs : Jobs k t.1 xs)
    (bound : 32 * xs.length < 2^28) :
    Walk (env k d t) (3200*xs.length+12) 2827 m (common t) (Tree.warpNine t xs) := by
  have T := h.ofText t
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  unfold Tree.warpNine
  refine Go.alu T rfl rfl rfl rfl rfl (a_gtu _ _) ?_
  refine Go.bra T rfl rfl rfl ?_ ?_
  · intro large
    have := ind_ne.mp large
    rw [ite_eq_right (by omega : ¬ln t < 8)]
    refine Go.alu T rfl rfl rfl rfl rfl (a_ne _ _) ?_
    refine Go.bra T rfl rfl rfl ?_ ?_
    · intro other
      have := ind_ne.mp other
      rw [ite_eq_right (by omega : ln t ≠ 8)]
      exact exit h rfl rfl
    intro mine
    have := ind_eq.mp mine
    rw [ite_eq_left (by omega : ln t = 8)]
    refine Go.mono (Go.sel ?_ (scheduler h jobs)) (by omega)
    exact ⟨rfl,rfl,trivial⟩
  intro small
  have := ind_eq.mp small
  have hm : ln t < 8 := by omega
  rw [ite_eq_left hm]
  refine Go.sel ?_ (maskStart h jobs hm bound)
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.SparseAttention

#print axioms Lachesis.SparseAttention.Walk.warpNine
