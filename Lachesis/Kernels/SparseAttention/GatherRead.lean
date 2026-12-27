import Kernels.SparseAttention.GatherRegs
import Kernels.SparseAttention.Input

/-! # PCs 2189–2201, the four vectors of slot numbers -/

namespace Lachesis.SparseAttention
open Front Flow

def Tree.gRead (k : KLaunch) (r j u : Nat) (q : Tree) : Tree :=
  (List.range 4).foldr (fun g => slots k r (64*j + Box.first u g) 4) q

namespace Walk
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m u r p I j : Nat} {q : Tree}

set_option maxRecDepth 4096
set_option maxHeartbeats 900000
set_option pp.maxSteps 240

theorem gRead (h : Setup k d) (hu : u < 4) (hr : r < rows k) (hj : j < 32)
    (cont : Walk (env k d t) n 2202 m (Gather.loaded k u r p I j) q) :
    Walk (env k d t) (n+13) 2189 m (Gather.loop k u r p I j) (Tree.gRead k r j u q) := by
  have ht := h.ofText t
  have hr' := h.rows_lt
  have room := h.area .ids
  simp only [Arr.size] at room
  let a := Arr.ids.addr k
  let base := 2048*r+64*j
  let atG (g : Nat) := a+4*(2048*r+(64*j+Box.first u g))
  have area : a+rows k*8192 < 2^64 := room
  have lt (g : Nat) (hg : g < 4) : atG g < 2^64 := by unfold atG Box.first; omega
  have x0 : AluOp.apply (.shl 32) [j,6] = 64*j := by
    rw [a_shl (P := 64) rfl]; omega
  have x1 : AluOp.apply (.cvt 64 32 false) [64*j] = 64*j := by rw [a_cvt]; omega
  have x2 : AluOp.apply (.add 64) [64*j,2048*r] = base := by rw [a_add]; unfold base; omega
  have x3 : AluOp.apply (.shl 64) [base,2] = 4*base := by
    rw [a_shl (P := 4) rfl]; unfold base; omega
  have x4 : AluOp.apply (.add 64) [a,4*base] = a+4*base := by rw [a_add]; unfold base; omega
  have x5 : AluOp.apply (.add 64) [a+4*base,16*(4+u)] = atG 1 := by
    rw [a_add]; unfold base atG Box.first; omega
  have x6 : AluOp.apply (.add 64) [atG 1,18446744073709551552] = atG 0 := by
    rw [a_add]; unfold atG Box.first; omega
  have x7 : AluOp.apply (.add 64) [atG 1,64] = atG 2 := by
    rw [a_add]; unfold atG Box.first; omega
  have x8 : AluOp.apply (.add 64) [atG 1,128] = atG 3 := by
    rw [a_add]; unfold atG Box.first; omega
  refine Go.alu ht rfl rfl rfl rfl rfl x0 ?_
  refine Go.alu ht rfl rfl rfl rfl rfl x1 ?_
  refine Go.alu ht rfl rfl rfl rfl rfl x2 ?_
  refine Go.alu ht rfl rfl rfl rfl rfl x3 ?_
  refine Go.alu ht rfl rfl rfl rfl rfl x4 ?_
  refine Go.alu ht rfl rfl rfl rfl rfl x5 ?_
  refine Go.alu ht rfl rfl rfl rfl rfl x6 ?_
  refine slots (pc := 2196) (i := 64*j + Box.first u 0) (ds := [2535,2536,2537,2538]) h hr ?_ ?_ (.inr rfl) rfl rfl ?_ ?_
  · simp only [List.length_cons,List.length_nil,Box.first]; omega
  · simp only [List.length_cons,List.length_nil,Box.first]; omega
  · exact Gather.disp (r := 2534) rfl (lt 0 (by decide))
  refine Go.alu ht rfl rfl rfl rfl rfl x7 ?_
  refine slots (pc := 2198) (i := 64*j + Box.first u 1) (ds := [2540,2541,2542,2543]) h hr ?_ ?_ (.inr rfl) rfl rfl ?_ ?_
  · simp only [List.length_cons,List.length_nil,Box.first]; omega
  · simp only [List.length_cons,List.length_nil,Box.first]; omega
  · exact Gather.disp (r := 2533) rfl (lt 1 (by decide))
  refine Go.alu ht rfl rfl rfl rfl rfl x8 ?_
  refine slots (pc := 2200) (i := 64*j + Box.first u 2) (ds := [2545,2546,2547,2548]) h hr ?_ ?_ (.inr rfl) rfl rfl ?_ ?_
  · simp only [List.length_cons,List.length_nil,Box.first]; omega
  · simp only [List.length_cons,List.length_nil,Box.first]; omega
  · exact Gather.disp (r := 2539) rfl (lt 2 (by decide))
  refine slots (pc := 2201) (i := 64*j + Box.first u 3) (ds := [2549,2550,2551,2552]) h hr ?_ ?_ (.inr rfl) rfl rfl ?_ (Go.sel ?_ cont)
  · simp only [List.length_cons,List.length_nil,Box.first]; omega
  · simp only [List.length_cons,List.length_nil,Box.first]; omega
  · exact Gather.disp (r := 2544) rfl (lt 3 (by decide))
  repeat' first | refine And.intro rfl ?_ | exact True.intro

end Walk
end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Walk.gRead
