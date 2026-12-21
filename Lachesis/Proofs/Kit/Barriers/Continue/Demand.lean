import Proofs.Kit.Barriers.Continue.Range
import Proofs.Kit.Barriers.Continue.Basic

/-!
# Next-step operands to resolve statically

The condition on a register fragment is the premise of tc_load_some
and tc_store_some. The condition on a named barrier is independent of
the thread count. A successful prefetch needs a mapped descriptor.
No conditions here justify overlap or the results of reads.
-/

namespace Lachesis.Flow.Barriers.Footprints
open Front

def sources : Instr Nat → Option (List (Src Nat))
  | .bar b k _ | .mbInit b k | .arrive _ _ _ b k _ | .tryCancel b k _ => some [b,k]
  | .commit a _ | .waitLoop _ _ _ a .. | .mapa _ a _ | .prefetchMap a
  | .ld _ (.sp .shared) _ _ a | .st _ (.sp .shared) _ a _
  | .tcLd _ _ _ a .. | .tcSt _ _ a .. => some [a]
  | _ => none

def lane (r n k : Nat) : Bool :=
  let a := n % 2^32
  let j := a % 2^16
  a == 2^16 * (32 * (r%4)) + j && j+k ≤ 512

def allow (x : Var) (maps : List Nat) (r : Nat) : Instr Nat → List Nat → Bool
  | .bar _ _ f,[b,k] =>
    let n := k % 2^32
    b % 2^32 < 16 && (if n = 0 then f != .arrive else n % 32 == 0)
  | .mbInit ..,[a,n] | .arrive ..,[a,n] => fits x a 8 && (mbCount (n%2^32)).isSome
  | .commit ..,[a] | .waitLoop ..,[a] => fits x a 8
  | .mapa ..,[a] => (mapaOf 1 a 0).isSome
  | .tryCancel ..,[a,b] => fits x a 16 && fits x b 8
  | .prefetchMap ..,[a] => maps.contains a
  | .ld _ (.sp .shared) k ds _,[a] => fits x a (k*ds.length)
  | .st _ (.sp .shared) k _ xs,[a] => fits x a (k*xs.length)
  | .tcLd _ false ds _ o _,[a] => lane r (a+o) ds.length
  | .tcSt _ false _ o _ xs,[a] => lane r (a+o) xs.length
  | .shfl ..,_ | _,[] => true
  | _,_ => false

def watch (x : Var) (maps : List Nat) : Watch := ⟨sources,fun r _ i => allow x maps r i.2⟩

def addresses (d : KDecoded) (ids : List Nat) := ids.filterMap fun i =>
  (d.params[i]?).map fun p => paramGeneric + p.base

def audit {Q : Type} (s : Description Q) (fuel n capacity : Nat) (ids : List Nat) (d : KDecoded) :=
  (array d capacity).any fun x =>
    (watch x (addresses d ids)).sweep s.crew d.body fuel s.control n

def pending (i : Instr Nat) := Operands.pending i && (sources i).isNone

end Lachesis.Flow.Barriers.Footprints
