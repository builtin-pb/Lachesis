import Kernels.FA4SplitContext.SoftFeedPlan
import Kernels.FA4SplitContext.SoftCells
import Kernels.FA4SplitContext.MatrixWalk
import Proofs.Kit.Matrix.Handoff

/-! # The tensor events of each matrix product

The two groups for a key tile have twelve and four slices respectively.
Their packed read values are left open until the writers are known. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Exec
open Dispatch (Location)
open Corr.Fix (Block)
open Soft.Feed (MatrixLane Commit Received)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}

structure ProductEvents (H : History c S p f a) where
  issue : H.E
  left : H.E
  right : H.E
  acc : H.E
  write : H.E
  packed : Nat

structure ProductAt (H : History c S p f a) (x col n : Nat)
    (d : ProductEvents H) : Prop where
  issued : ∃ t : S.Thread, ∃ i, MatrixLane x t ∧
    H.X.ev d.issue = .own t (t,i) 0 (.issue (.mma col (128,n) false))
  stored : H.X.ev d.write = .unit d.issue ⟨cells x col n,.write .weak d.packed⟩
  fits : d.packed < 2^(32*(128*n))

def Accumulated (H : History c S p f a) (x col n : Nat) (d : ProductEvents H) :=
  H.X.ev d.acc = .unit d.issue
    ⟨cells x col n,.read .weak (.feed .acc) (H.X.rv d.acc)⟩

structure Groups (H : History c S p f a) where
  qk : Nat → Nat → ProductEvents H
  pv : Nat → Nat → ProductEvents H

structure Recorded (H : History c S p f a) (B : Block c) (x u : Nat)
    (g : Groups H) : Prop where
  score : ∀ j < Soft.size B, ∀ d < 12, ProductAt H x (64*u) 64 (g.qk j d)
  value : ∀ j < Soft.size B, ∀ d < 4, ProductAt H x (128+128*u) 128 (g.pv j d)
  runningScore : ∀ j < Soft.size B, ∀ d < 12, 0 < d →
    Accumulated H x (64*u) 64 (g.qk j d)
  runningValue : ∀ j < Soft.size B, ∀ d < 4, 0 < j+d →
    Accumulated H x (128+128*u) 128 (g.pv j d)
  probability : ∀ j < Soft.size B, ∀ d < 4,
    let m := g.pv j d
    H.X.ev m.left = .unit m.issue ⟨cells x (32+64*u+8*d) 8,.read .weak (.feed .tmem) (H.X.rv m.left)⟩
  scoreOrder : ∀ j < Soft.size B, ∀ d < 12, ∀ k < Soft.size B, ∀ i < 12,
    12*j+d < 12*k+i → H.X.po (g.qk j d).issue (g.qk k i).issue
  valueOrder : ∀ j < Soft.size B, ∀ d < 4, ∀ k < Soft.size B, ∀ i < 4,
    4*j+d < 4*k+i → H.X.po (g.pv j d).issue (g.pv k i).issue
  beforeScore : ∀ k < Soft.size B, ∀ j < k, ∀ d < 4, ∀ i < 12,
    H.X.po (g.pv j d).issue (g.qk k i).issue
  posted : ∀ j < Soft.size B, ∃ e q, Commit H x u j e ∧ H.X.issueOf e = some q ∧
    (∀ d < 12, H.X.po (g.qk j d).issue q) ∧
    ∀ k < j, ∀ d < 4, H.X.po (g.pv k d).issue q
  lower : ∀ j < Soft.size B, ∃ q, Received H x u .lower j q ∧
    (∀ d < 4, H.X.BasePath q (g.pv j d).issue) ∧
    ∀ k < Soft.size B, j < k → ∀ d < 12, H.X.BasePath q (g.qk k d).issue
  upper : ∀ j < Soft.size B, ∃ q, Received H x u .upper j q ∧
    (∀ d < 4, 2 ≤ d → H.X.BasePath q (g.pv j d).issue) ∧
    ∀ k < Soft.size B, j < k → ∀ d < 12, H.X.BasePath q (g.qk k d).issue

/-- A noninitial asynchronous write to this half is a matrix output
or a lane transfer from the corresponding warp group. -/
def Writer (H : History c S p f a) (x : Nat) (score : Bool) (w : H.E) :=
  ∃ t : S.Thread, ∃ i z b, t.1.val=1 ∧ t.2.1.val=x ∧
    (if score then t.2.2.val < 256 else t.2.2.val/128=2) ∧
    H.X.ev z = .own t (t,i) 0 (.issue .tcSt) ∧ H.X.ev w = .unit z b

structure Sources (H : History c S p f a) (B : Block c) (x u : Nat)
    (g : Groups H) : Prop where
  scores : ∀ {w r k}, k < 64 → H.X.Writes w → H.X.In w (some 1,.cell x r (64*u+k)) →
    H.X.IsInit w ∨ H.X.IsThread w ∨ Writer H x true w ∨
      ∃ j < Soft.size B, ∃ d < 12, w = (g.qk j d).write
  values : ∀ {w r k}, k < 128 → H.X.Writes w → H.X.In w (some 1,.cell x r (128+128*u+k)) →
    H.X.IsInit w ∨ H.X.IsThread w ∨ Writer H x false w ∨
      ∃ j < Soft.size B, ∃ d < 4, w = (g.pv j d).write

end Lachesis.FA4SplitContext.Tile.Matrix

