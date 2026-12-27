import Kernels.SparseAttention.RotaryRegs

/-! # The eight rotary pieces and their shared completion -/

namespace Lachesis.SparseAttention.Walk
open Front Flow Rotary
variable {k : KLaunch} {d : KDecoded} {th : Thread k}
  {n pc m r p i t l g : Nat} {b : Regs} {q : Tree}

private theorem target {x : Nat} (hl : l < 64) (hg : g < 8)
    (hx : b.lookup x = some (adr (offset l g))) :
    opd 0 b (.disp x 32 0) = some (adr (offset l g)) := by
  have h := (fit hl hg).1
  unfold smBytes at h
  rw [opd,hx]
  change some (ofInt 32 (((adr (offset l g)) : Int)+0)) = _
  rw [Int.add_zero, ofInt_nat (by unfold adr; omega)]

private theorem laneShift (l : Nat) :
    AluOp.apply (.mulWide 32 true) [8*(l%8),2] = 16*(l%8) := by
  rw [wide32 (by omega) (by decide)]
  omega

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option pp.maxSteps 300

theorem rotaryCopies (h : Setup k d) (hl : l < 64)
    (cont : Walk (env k d th) n 3188 m (loop k l r p i t) q) :
    Walk (env k d th) (n+77) 3111 m (loaded k l r p i t)
      (Tree.fence (.proxy (.sp .shared)) (Tree.rotaryCopies k th.1 r l t
        (Tree.rotaryArrive th.1 (i+t) l q))) := by
  have T := h.ofText th
  refine fence h rfl rfl ?_
  iterate 3 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (laneShift l) ?_
  iterate 5 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine rotaryCopy h hl (by decide) rfl rfl (target hl (by decide) rfl) rfl
    (address h l) (congrArg some (Rotary.size h (Box.word_lt k _))) ?_
  iterate 7 (
    iterate 8 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
    refine rotaryCopy h hl (by decide) rfl rfl (target hl (by decide) rfl) rfl
      (address h l) (congrArg some (Rotary.size h (Box.word_lt k _))) ?_)
  iterate 2 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine rotaryArrive h rfl rfl rfl ?_
  refine Go.sel ?_ cont
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.SparseAttention.Walk
