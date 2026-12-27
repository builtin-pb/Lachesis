import Kernels.SparseAttention.GatherRegs

/-! # The skipped branch, PCs 2379–2391 -/

namespace Lachesis.SparseAttention.Walk
open Front Flow

set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option pp.maxSteps 250

theorem gSkip {k : KLaunch} {d : KDecoded} {t : Thread k}
    {n m u r p I j : Nat} {q : Tree}
    (h : Setup k d)
    (cont : Walk (env k d t) n 2392 m (Gather.loop k u r p I j) q) :
    Walk (env k d t) (n+13) 2379 m (Gather.ready k u r p I j)
      (Tree.complete t.1 (Box.target ((I+j)%3) 0) ((I+j)/3) (1+16*u)
        (Tree.complete t.1 (Box.target ((I+j)%3) 4) ((I+j)/3) (1+16*u) q)) := by
  have ht := h.ofText t
  let s := (I+j)%3
  have hs : s < 3 := Nat.mod_lt _ (by decide)
  have low (i : Nat) (hi : i < 8) : adr (Box.target s i) < 2^24 := by
    unfold adr Box.target
    omega
  have sum : AluOp.apply (.add 32) [adr (8*s),8*s] = adr (16*s) := by
    rw [a_add]; unfold adr; omega
  have bot : AluOp.apply (.add 32) [adr (16*s),229488] = adr (Box.target s 0) := by
    rw [a_add]; unfold adr Box.target; omega
  have top : AluOp.apply (.add 32) [adr (16*s),229496] = adr (Box.target s 4) := by
    rw [a_add]; unfold adr Box.target; omega
  refine Go.alu ht rfl rfl rfl rfl rfl sum ?_
  refine Go.alu ht rfl rfl rfl rfl rfl bot ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  refine mapa h rfl rfl rfl rfl (low 0 (by decide)) ?_
  iterate 3 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine complete h rfl rfl rfl (Gather.disp rfl ((low 0 (by decide)).trans (by decide)))
    rfl (Box.target_ok hs (by decide)) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl top ?_
  refine mapa h rfl rfl rfl rfl (low 4 (by decide)) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine complete h rfl rfl rfl (Gather.disp rfl ((low 4 (by decide)).trans (by decide)))
    rfl (Box.target_ok hs (by decide)) ?_
  refine Go.sel ?_ cont
  repeat' first | refine And.intro rfl ?_ | exact True.intro

end Lachesis.SparseAttention.Walk

#print axioms Lachesis.SparseAttention.Walk.gSkip
