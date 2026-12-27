import Kernels.SparseAttention.GatherBounds
import Kernels.SparseAttention.GatherHalves
import Kernels.SparseAttention.GatherSkip

/-! # PCs 2227–2391, choose the two credit streams from the slot registers -/

namespace Lachesis.SparseAttention.Walk
open Front Flow

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option pp.maxSteps 200

theorem gPay {k : KLaunch} {d : KDecoded} {t : Thread k}
    {n m u r p I j : Nat} {q : Tree}
    (h : Setup k d) (hu : u < 4) (hj : j < 32)
    (cont : Walk (env k d t) n 2392 m (Gather.loop k u r p I j) q) :
    Walk (env k d t) (n+152) 2227 m (Gather.ready k u r p I j)
      (Tree.gPay k t.1 r j ((I+j)%3) u ((I+j)/3) q) := by
  have ht := h.ofText t
  have eq := Gather.verdict h r u hj
  refine Go.alu ht rfl rfl rfl rfl rfl (a_gtu _ _) ?_
  iterate 15 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (a_lts _ _) ?_
  iterate 16 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (a_eq _ _) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl ind_or ?_
  refine Go.alu ht rfl rfl rfl rfl rfl ind_and ?_
  refine Go.bra ht rfl rfl rfl ?_ ?_
  · intro yes
    rw [Tree.gPay,ite_eq_left (eq.mp (ind_ne.mp yes))]
    refine Go.mono (Go.sel ?_ (gSkip h cont)) (by omega)
    repeat' first | refine And.intro rfl ?_ | exact True.intro
  · intro no
    rw [Tree.gPay,ite_eq_right (mt eq.mpr (ind_eq.mp no))]
    refine Go.sel ?_ (gFirst h hu (gSecond h hu cont))
    repeat' first | refine And.intro rfl ?_ | exact True.intro

end Lachesis.SparseAttention.Walk

#print axioms Lachesis.SparseAttention.Walk.gPay
