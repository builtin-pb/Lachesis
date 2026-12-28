import Kernels.FA4Backward.Main.Chunks

/-! # Packed Tensor Memory A with shared G or Q

The first dV tile clears the accumulator by immediate operand.
dK uses a register for the first-instruction predicate at both sites.
The seven later instructions in all four groups add into C.
-/

namespace Lachesis.Backward.Main.Chunks
open Front Setup Script Lachesis.Flow

set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

variable {S : Launches} {D : Setup S} {t : S.Thread} {b : Regs}
  {p d v a o first : Nat}

def kvRegs (p a o : Nat) : Regs :=
  let r := if p = 1070 then 828 else if p = 1346 then 1001 else 741
  [(r,a),(r+2,(1024+o)/16),(r+5,a+128)]

def kvArgs (p a o first : Nat) : Regs :=
  (if p = 921 then 736 else if p = 1292 then 978 else 766,first) :: kvRegs p a o

def kv (D : Setup S) (t : S.Thread) (p a o first : Nat) : List Act :=
  eight D t p (fun j => Product.kv t a o j (if j = 0 then first != 0 else true))

theorem packed (h : Active D t) (he : block t%2 = 0)
    (site : p = 921 ∧ d = 748 ∧ first = 0 ∨ p = 1070 ∧ d = 835 ∨
      p = 1292 ∧ d = 979 ∧ first = 1 ∨ p = 1346 ∧ d = 1008)
    (ha : a = 0 ∨ a = 256) (ho : o = 82944 ∨ o = 99328) (small : first < 2)
    (hb : Live d b) (args : Keeps b (kvArgs p a o first)) :
    Span t p (p+30) v v b b 1 (kv D t p a o first) := by
  have test : AluOp.apply (.setp .ne 32 false) [first,0] = first := by
    interval_cases first <;> rfl
  intro n m log f done cont
  rw [kv,Chunks.split,show p+30-p = 30 by omega]
  refine expose hb args ?_
  rcases site with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    refine election h rfl rfl ?_
    intro u
    iterate 6 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu h.text rfl rfl rfl rfl rfl test ?_
    refine h.kv_mma he ha ho (i:=0) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro _ _
    iterate 2 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
    refine h.kv_mma he ha ho (i:=1) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro _ _
    iterate 2 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
    refine h.kv_mma he ha ho (i:=2) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro _ _
    iterate 2 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
    refine h.kv_mma he ha ho (i:=3) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro _ _
    iterate 2 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
    refine h.kv_mma he ha ho (i:=4) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro _ _
    iterate 2 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
    refine h.kv_mma he ha ho (i:=5) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro _ _
    iterate 2 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
    refine h.kv_mma he ha ho (i:=6) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro _ _
    iterate 2 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
    refine h.kv_mma he ha ho (i:=7) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro _ _
    exact Go.sel (restore hb args 23 rfl rfl) (cont _)

end Lachesis.Backward.Main.Chunks
