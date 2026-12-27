import Kernels.SparseAttention.SoftStart
import Kernels.SparseAttention.SoftStore
import Kernels.SparseAttention.OutputCells

/-! # Acquiring the two score blocks

Warp w reads 64 scores at Tensor Memory row 32w+lane, keeping
the first 32 for w < 2 and the second 32 otherwise. It will send
the other 32 to the peer warp. -/

namespace Lachesis.SparseAttention
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

namespace Soft

def atStage (t : Thread k) (r p i j top total center : Nat) : Regs :=
  (120,i)::(129,i/3%2)::(132,adr (8*(i%3)))::loop t r p i j top total center

def blocks (f g : Nat → Nat) (b : Regs) : Regs :=
  ((List.range 32).map fun i => (139+i,f i)) ++
  ((List.range 32).map fun i => (172+i,g i)) ++ b

def tensorWord (u : Told) (v : Pick) (j : Nat) := (u.unit 0 j).loaded 4 (v.num j)

end Soft

open Soft

namespace Tree

def scoreRead (t : Thread k) (pc a : Nat) (next : (Nat → Nat) → Tree) : Tree :=
  .ask (tcRead t pc (tmemAt (2097152*wp t+a) 0 0)
    ((List.range 32).map fun z => Loc.cell t.1 t.2 (a+z)) (fun _ _ => True))
    fun u v => next (tensorWord u v)

def scoreBlocks (t : Thread k) (next : (Nat → Nat) → (Nat → Nat) → Tree) : Tree :=
  if wp t < 2 then scoreRead t 196 400 fun f => scoreRead t 198 432 (next f)
  else scoreRead t 201 400 fun g => scoreRead t 203 432 fun f => next f g

def softFetch (t : Thread k) (i : Nat) (next : (Nat → Nat) → (Nat → Nat) → Tree) : Tree :=
  bar t 179 (sync (wp t)) <| wait t.1 (229432+8*(i%3)) (i/3+1) <|
    wait t.1 (229576+8*(i%3)) (i/3+1) <| fence .tcAfter <| scoreBlocks t next

end Tree

namespace Walk
variable {n m r p i j x y z : Nat} {next : (Nat → Nat) → (Nat → Nat) → Tree}

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option pp.maxSteps 170

private theorem scoreBlocks (h : Setup k d) (hw : wp t < 4)
    (cont : ∀ f g, Walk (env k d t) n 204 (m+2) (blocks f g (atStage t r p i j x y z)) (next f g)) :
    Walk (env k d t) (n+6) 194 m
      ((121,ind (1 < wp t))::atStage t r p i j x y z) (Tree.scoreBlocks t next) := by
  have T := h.ofText t
  have a (c : Nat) (hc : c < 512) :
      AluOp.apply (.add 32) [2097152*wp t,c] = 2097152*wp t+c :=
    (a_add ..).trans (Nat.mod_eq_of_lt (by omega))
  unfold Tree.scoreBlocks
  split
  · refine Go.past T rfl rfl rfl (by unfold ind; split <;> omega) ?_
    refine Go.alu T rfl rfl rfl rfl rfl (a 400 (by decide)) ?_
    refine tcLd h rfl rfl rfl (Output.tc_at hw (by decide)) fun u v _ => ?_
    refine Go.alu T rfl rfl rfl rfl rfl (a 432 (by decide)) ?_
    refine tcLd h rfl rfl rfl (Output.tc_at hw (by decide)) fun u' v' _ => ?_
    refine Go.jump T rfl rfl ?_
    refine Go.sel ?_ (cont (tensorWord u v) (tensorWord u' v'))
    repeat' first | refine And.intro rfl ?_ | exact True.intro
  · refine Go.taken T rfl rfl rfl (by rw [ind_ne]; omega) ?_
    refine Go.alu T rfl rfl rfl rfl rfl (a 400 (by decide)) ?_
    refine tcLd h rfl rfl rfl (Output.tc_at hw (by decide)) fun u v _ => ?_
    refine Go.alu T rfl rfl rfl rfl rfl (a 432 (by decide)) ?_
    refine tcLd h rfl rfl rfl (Output.tc_at hw (by decide)) fun u' v' _ => ?_
    refine Go.sel ?_ ((cont (tensorWord u' v') (tensorWord u v)).mono (by omega))
    repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem softFetch (h : Setup k d) (hw : wp t < 4) (hi : i < 2^28)
    (cont : ∀ f g, Walk (env k d t) n 204 (m+3)
      (blocks f g (atStage t r p i j x y z)) (next f g)) :
    Walk (env k d t) (n+26) 174 m (loop t r p i j x y z) (Tree.softFetch t i next) := by
  have T := h.ofText t
  have hb : i < 2^32 := by omega
  have cases : wp t = 0 ∨ wp t = 1 ∨ wp t = 2 ∨ wp t = 3 := by omega
  have stage : i%3 = 0 ∨ i%3 = 1 ∨ i%3 = 2 := by omega
  refine Go.alu T rfl rfl rfl rfl rfl (w := i) rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := ind (1 < wp t))
    (by rcases cases with e|e|e|e <;> rw [e] <;> rfl) ?_
  iterate 3 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine bar h rfl rfl ?_ ?_ ?_
  · change some (AluOp.apply (.add 32) [AluOp.apply (.and 32) [wp t,1],9]) = _
    rcases cases with e|e|e|e <;> rw [e] <;> rfl
  · change some 64 = _
    rcases cases with e|e|e|e <;> rw [e] <;> rfl
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (div3 hb) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (mod3 hb) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (a_low (y := 1) (k := 1) rfl (by decide)) ?_
  iterate 2 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (8*(i%3)))
    (by rcases stage with e|e|e <;> rw [e] <;> rfl) ?_
  iterate 2 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine wait h rfl rfl ?_ rfl rfl (by unfold smBytes; omega) (response_phase (i/3)) ?_
  · change some (ofInt 32 (((AluOp.apply (.add 32) [adr (8*(i%3)),229432]) : Int) + 0)) = _
    rcases stage with e|e|e <;> rw [e] <;> rfl
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine wait h rfl rfl ?_ rfl rfl (by unfold smBytes; omega) (response_phase (i/3)) ?_
  · change some (ofInt 32 (((AluOp.apply (.add 32) [adr (8*(i%3)),229576]) : Int) + 0)) = _
    rcases stage with e|e|e <;> rw [e] <;> rfl
  refine fence h rfl rfl ?_
  refine Go.sel ?_ (scoreBlocks h hw cont)
  repeat' first | refine And.intro rfl ?_ | exact True.intro

end Walk
end Lachesis.SparseAttention
