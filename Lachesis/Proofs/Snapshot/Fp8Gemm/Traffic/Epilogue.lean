import Proofs.Snapshot.Fp8Gemm.Traffic.Observed

/-!
# Epilogue layout

The vector addresses are a permutation of four 16-byte cells in
a thread's 64-byte row. The same permutation is used in all four
strips. The single-element scale store uses a separate region.
-/

namespace Lachesis.Gemm.Traffic

open Project Front Flow

def storePC : Nat → Nat
  | 0 => 1484
  | 1 => 1594
  | 2 => 1705
  | _ => 1822

def cell (t col : Nat) := col ^^^ (t/2 % 4)

def vector (t strip col : Nat) := 512 + 8192*strip + 64*(t%128) + 16*cell t col

def scalar (t : Nat) := 33280 + 4*(t%128)

def row (pc r t n a : Nat) : Bool :=
  if pc == 1347 then n == 1 && a == base r (scalar t)
  else n == 4 && (List.range 4).any fun i => (List.range 4).any fun j =>
    pc == storePC i + j && a == base r (vector t i j)

def checkStore (pc : Nat) (l : Flow.Line) (ts : List Term) : Bool :=
  match l.2 with
  | .st _ (.sp .shared) 4 _ xs =>
    Slice.test cap (.var 0 :: .var 1 :: ts) fun
      | [r,t,a] => row pc r t xs.length a
      | _ => false
  | .st .. => false
  | _ => true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 24000000 in
theorem checkedStores : table.proves program.body inspect checkStore = true := by by_reduction

end Lachesis.Gemm.Traffic
