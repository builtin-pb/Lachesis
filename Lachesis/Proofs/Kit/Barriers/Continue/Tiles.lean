import Proofs.Kit.Barriers.Continue.Demand
import Proofs.Kit.TensorRows

/-!
# Transaction-counted tensor loads with clipped input

For packed unit-step rows a host map establishes the rank and the
number of shared bytes. Demand only the descriptor address, the
shared base and word, and one coordinate. The remaining signed
coordinates can take arbitrary values, including negative values.
-/

namespace Lachesis.Flow.Barriers.Tiles

open Front Exec.Protocol

structure Layout where
  descriptors : List Nat
  dimensions : Nat
  bytes : Nat

def fits (x : Var) (sh bytes : Nat) :=
  Footprints.fits x sh 128 && sh % 128 == 0 && sh+bytes ≤ x.base+x.size &&
    sh+bytes ≤ PTX.ctaSharedWindow

def sources : Instr Nat → Option (List (Src Nat))
  | .cpBulk (.sp .shared) (.sp .global) dst src (.tile [x::_]) (some mb) none false => some [dst,src,mb,x]
  | _ => none

def allow (x : Var) (layout : Layout) : Instr Nat → List Nat → Bool
  | .cpBulk _ _ _ _ (.tile [cs]) ..,[sh,desc,mb,p] =>
    cs.length == layout.dimensions && layout.descriptors.contains desc &&
      fits x sh layout.bytes && Footprints.fits x mb 8 && toInt 32 p % 16 == 0
  | .shfl ..,_ | _,[] => true
  | _,_ => false

def watch (x : Var) (layout : Layout) : Watch := ⟨sources,fun _ _ p => allow x layout p.2⟩

def audit {Q : Type} (s : Description Q) (fuel n capacity : Nat)
    (layout : KDecoded → Layout) (d : KDecoded) :=
  (Footprints.array d capacity).any fun x =>
    (watch x (layout d)).sweep s.crew d.body fuel s.control n

end Lachesis.Flow.Barriers.Tiles
