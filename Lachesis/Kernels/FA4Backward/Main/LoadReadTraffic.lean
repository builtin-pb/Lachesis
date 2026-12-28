import Kernels.FA4Backward.Main.LoadReadPlace
import Kernels.FA4Backward.Main.LoadReadTag
import Kernels.FA4Backward.Main.LoadReadRaw
import Kernels.FA4Backward.Main.ComputeValueElected

/-! # The control paths which access loader storage

The counted DMA labels already fix the ordinal of a tensor or stats
fill. For consumers we first use the product, iteration or epilogue
index and resolve the specific instruction within it separately. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 460000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h : Nat} {z : Feed} {b : Bool} {x y q f : H.E}
  {a : Tile.Plane} {v : Val} {op : AsyncOp} {p : Nat → Nat}

open FA4Causal (sm)

inductive Site (D : Setup S) (t : S.Thread) : Nat → Act → Prop where
  | loader {j : Nat} {a : Act} (tag : Label D t j a) : Site D t j a
  | mma {j : Nat} {p : Product t} (hw : warp t = 12) (even : block t%2 = 0)
      (elect : lane t = leader D t)
      (hit : (Issuer.products D t)[j]? = some (.mma p)) :
      Site D t (Issuer.site D t j) (.mma p)
  | statistic {i j : Nat} {dot : Bool} {g k : Nat} (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t)
      (hit : (Compute.iteration D t i)[j]? = some (Compute.Stats.action t dot g k)) :
      Site D t ((statBook D t).baseAt i+j) (Compute.Stats.action t dot g k)
  | store {j p : Nat} (hw : 4 ≤ warp t ∧ warp t < 12)
      (hit : (Final.program D t)[j]? = some (.store4 t p)) :
      Site D t ((statBook D t).baseAt (work D t)+j) (.store4 t p)
  | reduce {j p a k : Nat} (hw : 4 ≤ warp t ∧ warp t < 12)
      (hit : (Final.program D t)[j]? = some (.cpReduce D t p a k)) :
      Site D t ((statBook D t).baseAt (work D t)+j) (.cpReduce D t p a k)

def StatsByte (p : Nat) := 214016 ≤ p ∧ p < 215040

def Traffic (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat) :=
  ∀ ⦃e c p⦄, TileByte p ∨ StatsByte p → ¬ H.X.IsInit e → H.X.IsMemOp e →
    H.X.In e (some 1,sm c p) →
    ∃ t j a m r, Active D t ∧ Site D t j a ∧
      (H.runs t)[pos t j]? = some r ∧ shape t a m r ∧ AtIssue H t (pos t j) e

end Lachesis.Backward.Main.Load
