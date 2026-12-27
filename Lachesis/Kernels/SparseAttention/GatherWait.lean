import Kernels.SparseAttention.GatherRegs
import Kernels.SparseAttention.Arithmetic

/-!
# PCs 2202–2226, stage reuse

After its four slot reads a loader must hear the preceding PV on this
stage. In addition, tile 1 must hear the query copy and tile 2 must
hear that the old output reads have drained.
-/

namespace Lachesis.SparseAttention
open Front Flow

def Tree.gFree (c p j : Nat) (q : Tree) : Tree :=
  if j = 2 then wait c 229560 (p+1) q else
  if j = 1 then wait c 229416 (p+1) q else q

theorem Gather.parity (p : Nat) : Phase.odd .parity (p%2) = ((p+1)%2 == 0) := by
  rw [Phase.odd,Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
  omega

namespace Walk
variable {k : KLaunch} {d : KDecoded} {t : Thread k}
    {n m u r p I j : Nat} {q : Tree}

set_option maxRecDepth 4096
set_option maxHeartbeats 900000
set_option pp.maxSteps 250

theorem gFree (h : Setup k d) (hj : j < 32)
    (cont : Walk (env k d t) n 2215 m (Gather.loaded k u r p I j) q) :
    Walk (env k d t) (n+9) 2202 m (Gather.loaded k u r p I j) (Tree.gFree t.1 p j q) := by
  have ht := h.ofText t
  unfold Tree.gFree
  refine Go.alu ht rfl rfl rfl rfl rfl (a_eq _ _) ?_
  refine Go.bra ht rfl rfl rfl ?_ ?_
  · intro h2
    have := ind_ne.mp h2
    rw [ite_eq_left (by omega : j = 2)]
    iterate 3 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine wait h rfl rfl rfl rfl rfl (by decide) (Gather.parity p) ?_
    refine Go.mono (Go.sel ?_ cont) (by omega)
    repeat' first | refine And.intro rfl ?_ | exact True.intro
  intro h2
  have := ind_eq.mp h2
  rw [ite_eq_right (by omega : j ≠ 2)]
  refine Go.alu ht rfl rfl rfl rfl rfl (a_ne _ _) ?_
  refine Go.bra ht rfl rfl rfl ?_ ?_
  · intro h1
    have := ind_ne.mp h1
    rw [ite_eq_right (by omega : j ≠ 1)]
    refine Go.mono (Go.sel ?_ cont) (by omega)
    repeat' first | refine And.intro rfl ?_ | exact True.intro
  intro h1
  have := ind_eq.mp h1
  rw [ite_eq_left (by omega : j = 1)]
  iterate 3 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine wait h rfl rfl rfl rfl rfl (by decide) (Gather.parity p) ?_
  refine Go.jump ht rfl rfl (Go.sel ?_ cont)
  repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem gStage (h : Setup k d) (hi : I+j < 2^28)
    (cont : Walk (env k d t) n 2227 m (Gather.ready k u r p I j) q) :
    Walk (env k d t) (n+12) 2215 m (Gather.loaded k u r p I j)
      (Tree.wait t.1 (229464+8*((I+j)%3)) ((I+j)/3) q) := by
  have ht := h.ofText t
  have bound : I+j < 2^32 := by omega
  have low : AluOp.apply (.shl 32) [(I+j)%3,3] = 8*((I+j)%3) := by
    rw [a_shl (P := 8) rfl]; omega
  have off : AluOp.apply (.add 32) [1024,8*((I+j)%3)] = adr (8*((I+j)%3)) := by
    rw [a_add]; unfold adr; omega
  have word : AluOp.apply (.add 32) [adr (8*((I+j)%3)),229464] =
      adr (229464+8*((I+j)%3)) := by
    rw [a_add]; unfold adr; omega
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (div3 bound) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (mod3 bound) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (previous (i := (I+j)/3) (by omega)) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl low ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl off ?_
  refine Go.alu ht rfl rfl rfl rfl rfl word ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine wait h rfl rfl (Gather.disp rfl (by unfold adr; omega)) rfl rfl
    (by unfold smBytes; omega) ?_ (Go.sel ?_ cont)
  · rw [Phase.odd,Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
    omega
  repeat' first | refine And.intro rfl ?_ | exact True.intro

end Walk
end Lachesis.SparseAttention
