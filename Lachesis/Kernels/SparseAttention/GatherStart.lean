import Kernels.SparseAttention.GatherRegs
import Kernels.SparseAttention.Arithmetic
import Kernels.SparseAttention.Input

/-! # Gather warp startup and the immutable count -/

namespace Lachesis.SparseAttention
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m u r p I : Nat} {q : Tree}

def Tree.gStart (t : Thread k) (q : Tree) : Tree :=
  shfl t 2152 (wp t % 2^32) (wp t)
    (param k 72 8 (param k 24 4 (param k 56 8 (param k 96 4 (param k 4 4 q)))))

namespace Walk

set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option pp.maxSteps 240

theorem gStart (h : Setup k d) (hu : u < 4) (hw : wp t = 4+u)
    (cont : Walk (env k d t) n 2165 (m+1) (Gather.row k u t.1 0 0) q) :
    Walk (env k d t) (n+13) 2152 m (common t) (Tree.gStart t q) := by
  have ht := h.ofText t
  have a : AluOp.apply (.shl 32) [wp t,8] = 256*(4+u) := by
    rw [hw,a_shl (P := 256) rfl]; omega
  have b : AluOp.apply (.add 32) [256*(4+u),4294966272] = 256*u := by
    rw [a_add]; omega
  have c : AluOp.apply (.mulWide 32 true) [wp t,16] = 16*(4+u) := by
    rw [hw,wide32 (by omega) (by decide)]; omega
  have f : AluOp.apply (.shl 32) [256*u,1] = 512*u := by
    rw [a_shl (P := 2) rfl]; omega
  refine shfl h (v := wp t) (y := wp t) rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl a ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  iterate 5 refine param h rfl rfl rfl (by decide) ?_
  rw [h.host.topk,h.host.strides.2]
  refine Go.alu ht rfl rfl rfl rfl rfl b ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl c ?_
  refine Go.alu ht rfl rfl rfl rfl rfl f ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel ?_ cont
  repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem gCount (h : Setup k d) (hr : r < rows k)
    (cont : Walk (env k d t) n 2171 m ((2509,count k r)::Gather.row k u r p I) q) :
    Walk (env k d t) (n+6) 2165 m (Gather.row k u r p I) (Tree.length k r q) := by
  have ht := h.ofText t
  have room := h.area .len
  simp only [Arr.size] at room
  have nz := h.host.lengths
  have add : AluOp.apply (.add 64) [Arr.len.addr k,4*r] = Arr.len.addr k + 4*r := by
    rw [a_add,Nat.mod_eq_of_lt (by omega)]
  refine Go.alu ht rfl rfl rfl rfl rfl (a_eq _ _) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.past ht rfl rfl rfl (ind_zero (by omega)) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (h.len_offset hr) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl add ?_
  refine length h hr rfl rfl ?_ (Go.sel ?_ cont)
  · exact Gather.disp (r := 2511) rfl (by omega)
  repeat' first | refine And.intro rfl ?_ | exact True.intro

end Walk
end Lachesis.SparseAttention
