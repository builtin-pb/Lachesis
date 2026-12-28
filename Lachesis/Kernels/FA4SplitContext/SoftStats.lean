import Kernels.FA4SplitContext.SoftForm
import Kernels.FA4SplitContext.SoftGive
import Kernels.FA4SplitContext.SoftWrite
import Kernels.FA4SplitContext.CorrBarrier

/-! # Correspondence between the softmax lane and its correction lane -/

namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 16384
set_option maxHeartbeats 850000
open Front Flow Prepare Tile Partial
open Dispatch (Location)
open FA4Causal (fr)
open Corr.Fix (Block)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {m n i j k top prev α ref sum : Nat} {B : Block c} {D : Transcript}
  {tail : List (Entry Location)} {g : Nat → Nat}

def arrive64 (t : S.Thread) (pc : Nat) :=
  named (S.prog.env t) pc (syncId t.2.2.val) 64 false

def laneWord (t : S.Thread) (off : Nat) := shared t.2.1.val (number t.2.2.val off) 4

private theorem stats (H : History c S p f a) (ht : t.1.val = 1) (hw : t.2.2.val < 256)
    (off : Nat) (al : off%4=0) (hl : off ≤ 1340) :
    (S.prog.env t).bytes (.sp .shared) 4 4 (1024+number t.2.2.val off) =
      some (laneWord t off) :=
  array H ht rfl (by unfold number; omega) (by decide) (by unfold number; omega)

private theorem atWord {r : Regs} (hw : t.2.2.val < 256)
    (off : Nat) (hl : off ≤ 1340) (h : r.lookup 1854 = some (1024+4*t.2.2.val)) :
    opd 0 r (.disp 1854 32 off) = some (1024+number t.2.2.val off) := by
  rw [opd,h]
  change some (ofInt 32 (↑(1024+4*t.2.2.val : Nat)+(off:Int))) = _
  have small : 1024+number t.2.2.val off < 2^32 := by unfold number; omega
  rw [ofInt_add (by unfold number; omega) small]

def correction (t : S.Thread) (D : Transcript) (j : Nat) :=
  scalar 3015 (laneWord t 316) (fun _ => True) (some (D.scale (j+1)))

theorem first_bar (H : History c S p f a) (ht : t.1.val = 1)
    {r : Regs} (id : r.lookup 1845 = some (syncId t.2.2.val).val)
    (next : Walk (S.prog.env t) n 2649 (m+1) r tail) :
    Walk (S.prog.env t) (n+2) 2647 m r (fenceAt 2647 .tcBefore :: arrive64 t 2648 :: tail) := by
  have text := Tile.text H ht
  refine plain_fence text rfl rfl ?_
  exact syncNamed text (units H ht).1 _ 64 false rfl rfl id (by decide) next

theorem later_bar (H : History c S p f a) (ht : t.1.val = 1) (hw : t.2.2.val < 256)
    (fit : α < 2^32)
    (next : α = D.scale (j+1) → Walk (S.prog.env t) n 3018 (m+1) (fr pairKeys g ++
        (2651,ref)::(2652,α)::(2538,prev)::(2185,top)::rest B t.2.2.val i k j) tail) :
    Walk (S.prog.env t) (n+3) 3015 m (fr pairKeys g ++
        (2651,ref)::(2652,α)::(2538,prev)::(2185,top)::rest B t.2.2.val i k j)
      (correction t D j :: fenceAt 3016 .tcBefore :: arrive64 t 3017 :: tail) := by
  have text := Tile.text H ht
  refine write_scalar text rfl rfl (atWord hw 316 (by decide) rfl) rfl
    (stats H ht hw 316 rfl (by decide)) fit trivial fun eq => ?_
  refine plain_fence text rfl rfl ?_
  exact syncNamed text (units H ht).1 _ 64 false rfl rfl rfl (by decide) (next (eq _ rfl))

def reported (B : Block c) (D : Transcript) (top : Nat) :=
  D.done factor (high c B.b B.s) (c.nk B.b) (size B-1) top D.total

def report (t : S.Thread) (B : Block c) (D : Transcript) :=
  [scalar 3305 (laneWord t 316) (fun _ => True) (some D.total),
   scalar 3306 (laneWord t 1340) (reported B D) none,
   arrive64 t 3307]

theorem finish (H : History c S p f a) (ht : t.1.val = 1) (hw : t.2.2.val < 256)
    (ok : top < 2^32) (small : sum < 2^32)
    (done : D.done factor (high c B.b B.s) (c.nk B.b) (size B-1) top sum)
    (next : Walk (S.prog.env t) n 3308 (m+1) (leave c t.2.2.val i (k+size B)) tail) :
    Walk (S.prog.env t) (n+3) 3305 m (exit c t.2.2.val i (k+size B) top sum)
      (report t B D ++ tail) := by
  have text := Tile.text H ht
  refine write_scalar text rfl rfl (atWord hw 316 (by decide) rfl) rfl
    (stats H ht hw 316 rfl (by decide)) small trivial fun eq => ?_
  have good : reported B D top := by unfold reported; rwa [eq _ rfl] at done
  refine write_scalar text rfl rfl (atWord hw 1340 (by decide) rfl) rfl
    (stats H ht hw 1340 rfl (by decide)) ok good fun _ => ?_
  refine syncNamed text (units H ht).1 _ 64 false rfl rfl rfl (by decide) ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Soft
