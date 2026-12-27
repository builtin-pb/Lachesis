import Kernels.GatedDelta.InitWalk

/-! # The first warp

The elected lane initializes both directions of all sixteen channels.
Other lanes reach each of the same 32 elections. -/

namespace Lachesis.GatedDelta.Walk
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m : Nat} {b : Regs} {q : Tree}

set_option maxRecDepth 8192
set_option pp.maxSteps 250
set_option maxHeartbeats 1400000

theorem following (h : Setup k d) (hw : wp t = 0) (hl : ¬ elected t)
    (low : (firstRegs t ++ b).all (fun z => z.1 < 124) = true)
    (cont : Walk (env k d t) n 355 (m+32) (seeded t ++ (firstRegs t ++ b)) q) :
    Walk (env k d t) (n+153) 100 m (firstRegs t ++ b) (Tree.initialize t false q) := by
  have ht := h.ofText t
  have here : AluOp.apply (.setp .ne 32 false) [wp t,0] = 0 := by rw [hw]; rfl
  have skip : AluOp.apply (.not 1)
      [if k.leader t.1 (wp t) full % 32 = ln t then 1 else 0] ≠ 0 := by
    unfold elected at hl
    rw [if_neg hl]
    decide +kernel
  repeat' first
    | refine Go.alu ht rfl rfl rfl rfl rfl (a_low (x := t.2.val) (w := 32) (k := 5) (y := 31) rfl (by decide)) ?_
    | refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    | refine Go.past ht rfl rfl rfl here ?_
    | refine Go.taken ht rfl rfl rfl skip ?_
    | refine Walk.elect h rfl rfl rfl ?_
  refine select 135 124 cont low rfl rfl ?_
  repeat' first | refine And.intro rfl ?_ | exact True.intro

set_option maxHeartbeats 2000000 in
theorem leading (h : Setup k d) (hw : wp t = 0) (hl : elected t)
    (low : (firstRegs t ++ b).all (fun z => z.1 < 124) = true)
    (cont : Walk (env k d t) n 355 (m+32) (seeded t ++ (firstRegs t ++ b)) q) :
    Walk (env k d t) (n+255) 100 m (firstRegs t ++ b) (Tree.initialize t true q) := by
  have ht := h.ofText t
  have here : AluOp.apply (.setp .ne 32 false) [wp t,0] = 0 := by rw [hw]; rfl
  have go : AluOp.apply (.not 1)
      [if k.leader t.1 (wp t) full % 32 = ln t then 1 else 0] = 0 := by
    unfold elected at hl
    rw [if_pos hl]
    rfl
  repeat' first
    | refine Go.alu ht rfl rfl rfl rfl rfl (a_low (x := t.2.val) (w := 32) (k := 5) (y := 31) rfl (by decide)) ?_
    | refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    | refine Go.past ht rfl rfl rfl here ?_
    | refine Go.past ht rfl rfl rfl go ?_
    | refine Walk.elect h rfl rfl rfl ?_
    | refine Walk.init h rfl rfl rfl rfl (by decide +kernel) ?_
  refine select 167 124 cont low rfl rfl ?_
  repeat' first | refine And.intro rfl ?_ | exact True.intro

end Lachesis.GatedDelta.Walk
#print axioms Lachesis.GatedDelta.Walk.following
#print axioms Lachesis.GatedDelta.Walk.leading
