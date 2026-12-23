import Proofs.FA4Clc.Matrix.Execution
import Proofs.FA4Clc.Routing.Staging
import Proofs.FA4.Staging.Window

/-!
# A pair of input tensor boxes

The two Q halves are fixed for one tile. The key count at entry to
the tile determines the next K/V slot, including when a CTA takes
over another tile. Each slot is filled by two 16 KiB transfers.
-/

namespace Lachesis.FA4Clc.Proof.Input

open Front Flow
open FA4 (Thread Point Profile)
open FA4.Matrix (qBase kvBase)
open FA4.Staging (Source)

variable {ℓ : KLaunch} {w : Work ℓ}

structure Batch (w : Work ℓ) where
  i : Nat
  z : Nat
  src : Source
  tile : i ≤ w.stream.extra
  valid : src.valid (1+w.extra i) z

namespace Batch

def query (x : Block w) : Batch w :=
  ⟨x.tile,0,.q x.g,Nat.le_of_lt_succ x.ht,x.hg,rfl⟩

def pair (x : Block w) (v : Bool) : Batch w :=
  ⟨x.tile,x.z,.kv v,Nat.le_of_lt_succ x.ht,x.hz⟩

variable (b : Batch w)

def used (x : Block w) (o : Bool) :=
  (o = false ∧ b = query x) ∨ b = pair x o

def index (v : Bool) := 2*(w.keyStart b.i + b.z)+v.toNat

def base : Nat := match b.src with
  | .q g => qBase g
  | .kv v => kvBase (b.index v%3)

def full : Nat := match b.src with
  | .q g => 8*g
  | .kv v => FA4.Site.ring 32 (b.index v)

def empty : Nat := match b.src with
  | .q g => 16+8*g
  | .kv v => FA4.Site.ring 56 (b.index v)

def phase : Nat := match b.src with
  | .q _ => b.i
  | .kv v => b.index v/3

def load (u : Nat) : Point :=
  let pc := match b.src with
    | .q g => 462+34*g
    | .kv false => if b.z = 0 then 434 else 574
    | .kv true => if b.z = 0 then 530 else 612
  ⟨b.i+1,b.z,pc+10*u⟩

def guard (reuse : Bool) : Point :=
  let pc := match b.src with
    | .q g => 446+33*g
    | .kv false => if b.z = 0 then 414 else 553
    | .kv true => if b.z = 0 then 511 else 593
  ⟨b.i+1,b.z,pc+reuse.toNat⟩

def await : Point := match b.src with
  | .q g => ⟨b.i+1,0,815+71*g⟩
  | .kv false => ⟨b.i+1,b.z,if b.z = 0 then 819 else 1019⟩
  | .kv true => ⟨b.i+1,b.z+1,if b.z+1 = 1+w.extra b.i then 1210 else 965⟩

def release : Point := match b.src with
  | .q g => ⟨b.i+1,1+w.extra b.i,1202+4*g⟩
  | .kv false => ⟨b.i+1,b.z,if b.z = 0 then 950 else 1187⟩
  | .kv true => ⟨b.i+1,b.z+1,if b.z+1 = 1+w.extra b.i then 1305 else 1126⟩

end Batch

variable {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}

/-- The only data operand the profile must identify at an input copy
is its destination. The map, coordinates and signal are covered by
the same operand checks that prove the instruction can step. -/
structure Execution (w : Work ℓ) (f : Profile ℓ runs)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop where
  matrix : Matrix.Execution w f tape G
  flow : Routing.Handoffs f (Routing.Site w f) G
  site : ∀ {t p s}, Routing.Site w f t p s → f.Prior d t p ∧ Routing.named d p.pc s
  load : ∀ {t : Thread ℓ} {n mask dst src cs mb}, t.1 = w.home → n < (runs t).length →
    d.body[((tape t).st n).pc]? =
      some (mask,.cpBulk (.sp .shared) (.sp .global) dst src (.tile [cs]) (some mb) none false) →
    mask.eval ((ℓ.prog d).env t) ((tape t).st n) = some true →
    ∃ b : Batch w, ∃ u, u < 2 ∧ t.2.val/32 = 14 ∧ f.wins t ∧ f.pos t n = b.load u ∧
      ((tape t).st n).val ((ℓ.prog d).env t) dst = some (1024+b.base+16384*u)

end Lachesis.FA4Clc.Proof.Input
