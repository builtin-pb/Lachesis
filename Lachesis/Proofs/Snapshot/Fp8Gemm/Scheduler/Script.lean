import Proofs.Snapshot.Fp8Gemm.Scheduler.Cuts
import Proofs.Snapshot.Fp8Gemm.Shared

/-! # Scheduler turn in terms of the ordinal of a request

All three cursors advance together. At each advance one has the
complementary parity. The two final waits use this cursor for the
credit of the two last outstanding acknowledgements.
-/

namespace Lachesis.Gemm.Scheduler

open Project Flow

def slot (n : Nat) := n%2
def phase (n : Nat) := n/2%2
def credit (n : Nat) := 1-phase n

def word (off n : Nat) := off+8*slot n
def payload (n : Nat) := 352+16*slot n
def localAt (off n : Nat) := base 0 (word off n)

def state (l n : Nat) : Values :=
  [(132,some l),(605,some (duty l).arm.toNat),
   (606,some (credit n)),(607,some (slot n)),(608,some (slot n)),
   (609,some (phase n)),(610,some (slot n)),(611,some (phase n))]

def inputs (l n raw : Nat) : Valuation
  | 1 => slot n
  | 2 => phase n
  | 3 => credit n
  | 132 => l
  | 735 => localAt 320 n
  | 746 => base l (word 208 n)
  | 767 => raw
  | 781 => localAt 224 n
  | _ => 0

def arrive (a tx : Nat) : Request Nat :=
  .arrive (.strong (.relaxed,.relaxed) .cluster) .cluster a 1 tx

def acknowledge (n k : Nat) : Script :=
  .call k (.fence (.proxy (.sp .shared))) <|
  .call 1 (.fence (.restricted (.sharedCta true))) <|
  .call 2 (.peer (localAt 224 n) 0 (localAt 224 n)) <|
  .call 0 (arrive (localAt 224 n) 0) (.done 9)

def receive (n raw : Nat) (ok : Bool) (k : Nat) : Script :=
  .call k (.wait .acquire .cta (localAt 208 n) (phase n)) <|
  .call 2 (.load .weak (.sp .shared) 16 647 (base 0 (payload n)) raw) <|
  .call 0 (.status raw 64 ok) <|
    if ok then
      .call 4 (.field raw 64) <| .call 0 (.field raw 64) <|
      .call 0 (.field raw 64) (acknowledge n 0)
    else acknowledge n 7

def request (d : Duty) (l n raw : Nat) (ok : Bool) : Script :=
  .call 6 (.wait .acquire .cta (localAt 304 n) (phase n)) <|
  .call 2 (.peer (localAt 320 n) 0 (localAt 320 n)) <|
  .call 0 (arrive (localAt 320 n) 0) <|
  .call 4 (.wait .relaxed .cluster (localAt 224 n) (credit n)) <|
  .call 0 (.fence (.restricted (.sharedCluster true))) <|
    if d.arm then
      .call 3 (.peer (localAt 208 n) l (base l (word 208 n))) <|
      .call 0 (arrive (base l (word 208 n)) 16) <|
        if d.leads then
          .call 1 (.fence (.thread .release .cta)) <|
          .call 2 (.cancel (base 0 (payload n)) (localAt 208 n) true) <|
            receive n raw ok 11
        else receive n raw ok 12
    else receive n raw ok 17

def trailing (n : Nat) : Script :=
  .call 5 (.wait .acquire .cta (localAt 224 n) (credit n)) <|
  .call 8 (.wait .acquire .cta (localAt 224 (n+1)) (credit (n+1))) (.done 1)

end Lachesis.Gemm.Scheduler
