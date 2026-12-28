import Kernels.FA4SplitContext.SoftWrite
import Kernels.FA4SplitContext.CorrTrim
import Kernels.FA4Causal.Num

/-! # Decoding eight unpacks and the corresponding tensor instruction

Only eight inputs and the address are used on each side. Keeping
the rest of the bank abstract also avoids expanding earlier code to
retrieve its register numbers while matching the store.
-/

namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
open Front Flow Prepare
open FA4Causal.V (cellOf)
open Corr.Fix (Below)

variable {L : Type} {e : Env Reg L} {n m pc src dst cut a : Nat} {tail : List (Entry L)}
  {b : Regs} {Q v : Nat → Nat} {ls : List L}

def layout (pc src dst cut : Nat) : Prop :=
  (pc = 2862 ∧ src = 2354 ∧ dst = 1671 ∧ cut = 2432) ∨
  (pc = 2875 ∧ src = 2410 ∧ dst = 1848 ∧ cut = 2432) ∨
  (pc = 3199 ∧ src = 2787 ∧ dst = 1671 ∧ cut = 2865) ∨
  (pc = 3212 ∧ src = 2843 ∧ dst = 1848 ∧ cut = 2865)

theorem unpack (code : OfText e forward.line 5309 0)
    (site : layout pc src dst cut)
    (read : ∀ j < 8, b.lookup (src+3*j) = some (Q j))
    (reg : b.lookup dst = some a)
    (bound : a < 2^32) (cells : e.tcCells .s32x32b false 16 a 0 = some ls)
    (small : Below cut b)
    (next : (∀ i < 16, cellOf Q i = v i) → Walk e n (pc+9) (m+1) b tail) :
    Walk e (n+9) pc m b (part e (pc+8) a ls v :: tail) := by
  rcases site with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  all_goals
    refine Go.unpack (v:=Q 7) code rfl rfl (read 7 (by decide)) ?_
    refine Go.unpack (v:=Q 6) code rfl rfl (read 6 (by decide)) ?_
    refine Go.unpack (v:=Q 5) code rfl rfl (read 5 (by decide)) ?_
    refine Go.unpack (v:=Q 4) code rfl rfl (read 4 (by decide)) ?_
    refine Go.unpack (v:=Q 3) code rfl rfl (read 3 (by decide)) ?_
    refine Go.unpack (v:=Q 2) code rfl rfl (read 2 (by decide)) ?_
    refine Go.unpack (v:=Q 1) code rfl rfl (read 1 (by decide)) ?_
    refine Go.unpack (v:=Q 0) code rfl rfl (read 0 (by decide)) ?_
    exact write_part (w:=cellOf Q) code rfl rfl reg bound cells rfl rfl
      (fun _ _ => Nat.mod_lt _ (by decide)) fun eq => Corr.Fix.trim 16 small rfl rfl (next eq)

end Lachesis.FA4SplitContext.Soft
