import Proofs.Snapshot.Fp8Gemm.Iterations.Pass
import Proofs.Snapshot.Shared.Slice.Captured

/-! # Eight offsets at four shared memory ranks -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {r : Fin 4}

open Prologue
namespace Load

namespace Part
open Slice.Fragment

def localAddr (rank slot : Nat) : Term :=
  .binary (.add 32) (.unary .mov (.binary (.add 64) (Slice.window (.lit rank)) (.lit 1024)))
    (.binary (.shl 32) (.lit slot) (.lit 3))

def fresh (r s : Nat) : Term := .disp (localAddr r s) 32 0
def empty (r s : Nat) : Term :=
  .disp (.binary (.add 32) (localAddr r s) (.lit 64)) 32 0
def pair (r s : Nat) : Term :=
  .disp (.binary (.and 32) (localAddr r s) (.lit 4278190072)) 32 0

set_option maxRecDepth 64000
set_option maxHeartbeats 3000000

theorem words : ∀ r : Fin 4, ∀ s : Fin 8,
    value (fresh r s) = base r (8*s.val) ∧
    value (empty r s) = base r (64+8*s.val) ∧
    value (pair r s) = base (r.val/2*2) (8*s.val) := by decide +kernel

end Part

end Load

end Lachesis.Gemm.Iterations
