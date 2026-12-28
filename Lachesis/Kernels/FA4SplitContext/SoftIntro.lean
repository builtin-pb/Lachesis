import Kernels.FA4SplitContext.SoftWait

/-! # The two possible entrances into a 64-score block -/

namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 16384
set_option maxHeartbeats 700000
open Front Flow Prepare Tile Partial
open Dispatch (Location)
open Corr.Fix (Block)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {m n i j k top prev : Nat} {B : Block c} {tail : List (Entry Location)}

def ticketBank (B : Block c) (tid i k : Nat) : Regs :=
  [(1861,c.nk B.b),(1879,low c B.b B.s),(1881,high c B.b B.s)] ++ enter c tid i k

def ready (t : S.Thread) (i k : Nat) :=
  [readFlag t 2403 208 (i+k+1),readFlag t 2405 96 k,fenceAt 2406 .tcAfter]

def again (t : S.Thread) (k j : Nat) :=
  [readFlag t 2965 96 (k+j+1),fenceAt 2966 .tcAfter]

theorem intro_first (H : History c S p f a) (ht : t.1.val = 1) (hw : t.2.2.val < 256)
    (next : Walk (S.prog.env t) n 2407 m (first B t.2.2.val i k) tail) :
    Walk (S.prog.env t) (n+4) 2403 m (ticketBank B t.2.2.val i k) (ready t i k ++ tail) := by
  have text := Tile.text H ht
  have bounds : 0 < high c B.b B.s ∧ high c B.b B.s ≤ 1024 := by
    have a := (Partial.limits H.contract B.hb B.hs).1
    exact ⟨by omega,(H.contract.block_bounds B.hb B.hs).2.2.2.2.2.2.1⟩
  refine Tile.wait (v:=(i+k+1)%2) text rfl rfl (disp hw le_rfl rfl)
    (barloc H ht hw 208 rfl le_rfl) rfl ?_
  refine Go.alu (w:=high c B.b B.s-1) text rfl rfl rfl rfl rfl (by rw [a_add]; omega) ?_
  refine Tile.wait (v:=k%2) text rfl rfl (disp hw (by decide) rfl)
    (barloc H ht hw 96 rfl (by decide)) rfl ?_
  refine plain_fence text rfl rfl ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

theorem intro_later (H : History c S p f a) (ht : t.1.val = 1) (hw : t.2.2.val < 256)
    (next : Walk (S.prog.env t) n 2967 m (advance B t.2.2.val i k j top prev) tail) :
    Walk (S.prog.env t) (n+2) 2965 m (advance B t.2.2.val i k j top prev)
      (again t k j ++ tail) := by
  have text := Tile.text H ht
  refine Tile.wait (v:=(k+j+1)%2) text rfl rfl (disp hw (by decide) rfl)
    (barloc H ht hw 96 rfl (by decide)) rfl ?_
  refine plain_fence text rfl rfl ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Soft
