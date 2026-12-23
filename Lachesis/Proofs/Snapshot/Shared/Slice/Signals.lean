import Proofs.Snapshot.Shared.Slice.Fragment

/-!
# Operands needed to place contributions to a barrier

Observe a transfer's destination and acknowledgement word together.
The size of a tensor transfer still depends on the launch's map.
-/
namespace Lachesis.Slice
open Flow

def signals : Line → List (Src Nat)
  | (_,.waitLoop _ _ _ a _ v _ _ _ h) => [a,v] ++ h.toList
  | (_,.test _ _ a _ v _) => [a,v]
  | (_,.arrive _ _ _ a n tx) => [a,n,tx]
  | (_,.mbInit a n) => [a,n]
  | (_,.mbInval a) => [a]
  | (_,.commit a cm) => a :: cm.toList
  | (_,.cpBulk _ _ dst _ shape (some m) cm _) =>
    dst :: m :: cm.toList ++ match shape with | .bytes n => [n] | _ => []
  | (_,.tryCancel a m _) => [a,m]
  | _ => []

end Lachesis.Slice
