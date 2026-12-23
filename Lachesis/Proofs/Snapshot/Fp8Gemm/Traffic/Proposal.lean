import Proofs.Snapshot.Shared.Slice.Infer
import Proofs.Snapshot.Fp8Gemm.Program

/-!
# Shared addresses independent of the computed tile

Preserve the identity of the thread and its rank, but forget absolute
iteration numbers. Hints give the periods of the circulating cursors.
The joins, bounds, operand slices and transfer equations all have to
check against the decoded code.
-/

namespace Lachesis.Gemm.Traffic

open Flow

def period (d : Nat) : Nat :=
  if [341,371,409,714,752].contains d then 8
  else if [715,941].contains d then 4
  else if [343,345,607,608,610,716,949].contains d then 2
  else 1

def cap : Valuation
  | 0 => 4
  | 1 => 256
  | i+2 => period (i+1)

def seed : Nat → Option Term
  | 0 => some (.var 1)
  | 1 => some (.var 0)
  | d => if 1 < period d then some (.var (d+1)) else none

/-- For a predicated remote arrival observe the inputs to the
immediately preceding predicated map. The branches at 471 and 528 say which CTAs issue the second copy. -/
def inspect : Nat → Line → List (Src Nat)
  | _, (none,.arrive _ _ _ a n tx) => [a,n,tx]
  | _, (some (g,_),.mapa _ a j) => [.reg g,a,j]
  | _, (some (g,_),.arrive _ _ _ _ n tx) => [.reg g,n,tx]
  | _, (_,.mbInit a n) | _,(_,.alloc a n) | _,(_,.bar a n _) => [a,n]
  | _, (_,.tryCancel a m _) => [a,m]
  | _, (_,.commit a _) | _, (_,.waitLoop _ _ _ a ..) => [a]
  | _, (_,.ld _ (.sp .shared) _ _ a) | _, (_,.st _ (.sp .shared) _ a _) => [a]
  | 471, (some (g,_),.bra _) | 528, (some (g,_),.bra _) => [.reg g]
  | _, (_,.cpBulk _ _ a d _ m c _) => [a,d] ++ m.toList ++ c.toList
  | _, _ => []

/-- Whether the CTA follows in its pair, which the kernel reads off its grid column. -/
def supplied : Slice.Supply := [(253,194,.binary (.and 32) (.var 0) (.lit 1))]

def request : Slice.Request := ⟨inspect,seed,cap,8⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
noncomputable def table : Slice.Table := by_elab Slice.propose text request supplied

end Lachesis.Gemm.Traffic
