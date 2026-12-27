import Kernels.SparseAttention.SoftFinishLog
import Kernels.SparseAttention.Arithmetic

/-! # Per-head stores of the maximum and log-sum-exp -/

namespace Lachesis.SparseAttention
open Front Lachesis.Flow Soft
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

def Tree.softStats (t : Thread k) (r top z : Nat) (q : Tree) : Tree :=
  let off := 4*(64*r+t.2.val)
  remember (fun f => G .mul [top,ln2] (f 0)) fun f =>
  param k 112 8 <| store 4 (wordsAt k (Arr.mx.addr k + off) 4 1) [f 0] <|
  param k 120 8 <| store 4 (wordsAt k (Arr.lse.addr k + off) 4 1)
    [if z = negInf then posInf else z] q

namespace Walk

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

theorem softStats (h : Setup k d) {r p i top shift u z n m : Nat} {q : Tree}
    (hr : r < rows k) (ht : t.2.val < 64) (hz : z < 2^32)
    (cont : Walk (env k d t) n 1177 m (sumRegs t r p i top shift u) q) :
    Walk (env k d t) (n+13) 1164 m ((1526,z)::sumRegs t r p i top shift u)
      (Tree.softStats t r top z q) := by
  have T := h.ofText t
  have rowBound := h.rows_lt
  let j := 64*r+t.2.val
  have hj : j < 2^31 := by unfold j; omega
  have off : 4*j+4 ≤ rows k*256 := by unfold j; omega
  have mx := h.area .mx
  have lse := h.area .lse
  simp only [Arr.size] at mx lse
  have ma : 4 ∣ Arr.mx.addr k := h.host.aligned .mx
  have la : 4 ∣ Arr.lse.addr k := h.host.aligned .lse
  dsimp only [Tree.softStats]
  refine Go.alu T rfl rfl rfl rfl rfl (w := j)
    (by rw [a_mad]; exact Nat.mod_eq_of_lt (show j < 2^32 by omega)) ?_
  refine remember h (b := (1527,j)::(1526,z)::sumRegs t r p i top shift u)
    rfl rfl rfl rfl (AluOp.gives_total _ (by decide) _) fun val hv => ?_
  refine ⟨fun _ => val,hv,?_⟩
  refine param h rfl rfl rfl (by decide) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Arr.mx.addr k) rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 4*j)
    (by rw [wide32 hj (by decide),Nat.mul_comm]) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Arr.mx.addr k + 4*j) (by rw [a_add]; omega) ?_
  refine store h (a := Arr.mx.addr k + 4*j) rfl rfl ?_ rfl
    (h.words t .mx (by omega) ?_ (by decide) ?_) ?_
  · change some (ofInt 64 (((Arr.mx.addr k + 4*j : Nat) : Int) + 0)) = _
    rw [add_zero,ofInt_nat (by omega)]
  · simp only [Arr.size,List.length_singleton]; omega
  · rw [List.length_singleton]; omega
  refine param h rfl rfl rfl (by decide) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Arr.lse.addr k) rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Arr.lse.addr k + 4*j) (by rw [a_add]; omega) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (compareFlag _ _ _) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := if z = negInf then posInf else z)
    ((selectInf posInf z z).trans (by rw [Nat.mod_eq_of_lt hz])) ?_
  refine store h (a := Arr.lse.addr k + 4*j) rfl rfl ?_ rfl
    (h.words t .lse (by omega) ?_ (by decide) ?_) ?_
  · change some (ofInt 64 (((Arr.lse.addr k + 4*j : Nat) : Int) + 0)) = _
    rw [add_zero,ofInt_nat (by omega)]
  · simp only [Arr.size,List.length_singleton]; omega
  · rw [List.length_singleton]; omega
  refine Go.sel ?_ cont
  repeat' first | refine And.intro rfl ?_ | exact True.intro

end Walk
end Lachesis.SparseAttention
