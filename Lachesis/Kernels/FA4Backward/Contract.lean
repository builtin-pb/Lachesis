import Front.Prog
import Proofs.Kit.Host

/-! # A dense training call to FlashAttention-4

Five launches, four texts. The last text runs twice. See host.md for the selecting
call and for each field read by these entries. Sizes and strides below count elements
unless marked as bytes. Query lengths must be multiples of 32 (Sizes.full).
The last dK source read drains at kernel.ptx:3635. The stream orders the
global updates before conversion. No hypothesis on a floating-point data value. -/

namespace Lachesis.Backward
open Front

inductive Grad | q | k | v
  deriving DecidableEq

inductive Buffer
  | q | k | v | o | g | lse
  | dot | log₂ | accum (x : Grad) | result (x : Grad)
  deriving DecidableEq

def Buffer.input : Buffer → Bool
  | .q | .k | .v | .o | .g | .lse => true
  | _ => false

structure Call where
  batch : Nat
  heads : Nat
  queries : Nat
  keys : Nat
  base : Buffer → Nat

namespace Call
variable (c : Call)

def packs := 2 * c.heads
def tiles := c.queries / 32
def pairs := (c.keys + 255) / 256
def rows : Grad → Nat | .q => c.queries | _ => c.keys
def channels : Grad → Nat | .q => 8 * c.heads | _ => c.heads
def padded : Grad → Nat | .q => 4 * c.queries | _ => 256 * c.pairs
def groups : Grad → Nat | .q => c.packs | _ => c.heads

/-- Per head in scratch, in words. -/
def stride : Buffer → Nat
  | .accum x => 128 * c.padded x
  | _ => c.padded .q

def plane : Buffer → Nat
  | .accum x => c.groups x * c.stride (.accum x)
  | _ => c.packs * c.padded .q

def bytes (x : Buffer) : Nat := c.batch * match x with
  | .q | .o | .g => 256 * c.queries * c.channels .q
  | .k | .v => 256 * c.keys * c.heads
  | .lse => 4 * c.queries * c.channels .q
  | .result d => 256 * c.rows d * c.channels d
  | _ => 4 * c.plane x

/-- One row, one head, 128 consecutive BF16 words. -/
def matrix (x : Buffer) (b h i e : Nat) : Nat :=
  let (r, n) := match x with
    | .k | .v => (c.keys, c.heads)
    | .result d => (c.rows d, c.channels d)
    | _ => (c.queries, c.channels .q)
  c.base x + 2 * (((b * r + i) * n + h) * 128 + e)

/-- Q and G expose the four subheads as a separate axis for the two-CTA loads. -/
def view (x : Buffer) (height : Nat) : Tmap :=
  let axes : List Axis := if x = .q ∨ x = .g then
      [⟨4, 256, 4, 1⟩, ⟨c.queries, 2048*c.heads, height, 1⟩, ⟨c.packs, 1024, 1, 1⟩,
       ⟨c.batch, 2048*c.heads*c.queries, 1, 1⟩]
    else
      [⟨c.keys, 256*c.heads, height, 1⟩, ⟨c.heads, 256, 1, 1⟩, ⟨c.batch, 256*c.heads*c.keys, 1, 1⟩]
  { base := c.base x, axes := ⟨128, 2, 64, 1⟩ :: axes, span := 128, atom := 16 }

def maps : List (Nat × Tmap) :=
  [c.view .q 16, c.view .q 32, c.view .k 128, c.view .k 256, c.view .v 128,
   c.view .g 32, c.view .g 16].zipIdx.map fun (m,i) => (paramGeneric + slotSize * (15+i), m)

structure Sizes : Prop where
  positive : 0 < c.batch ∧ 0 < c.heads ∧ 0 < c.queries ∧ 0 < c.keys
  grid : c.batch ≤ 65535 ∧ c.packs ≤ 65535
  full : 32 ∣ c.queries
  words : 128 * c.padded .q < 2^31 ∧ 128 * c.padded .k < 2^31
  maps : 2048 * c.heads * c.queries < 2^40 ∧ 256 * c.heads * c.keys < 2^40

/-- Count the caller's writes of the two whole padded buffers here. The dQ zero
stores are part of the program, so its accumulator is allowed to start unwritten. -/
structure Memory (a : KLaunch) : Prop where
  allocated : ∀ x, c.base x ≠ 0 ∧ 16 ∣ c.base x ∧ a.Buffer (c.base x) (c.bytes x)
  fresh : ∀ x y, x.input = false → x ≠ y → Apart (c.base x) (c.bytes x) (c.base y) (c.bytes y)
  ready : ∀ x, x.input = true → a.Written (c.base x) (c.bytes x)
  zero : ∀ x ∈ [Grad.k, .v], ∀ j < c.bytes (.accum x), a.Holds (c.base (.accum x) + j) 1 0

def scratch (w : Nat) (x : Buffer) : Prop :=
  w.field 0 8 = c.base x ∧ w.field 24 8 = c.stride x ∧ w.field 32 8 = c.plane x

structure Prepare (a : KLaunch) : Prop where
  shape : a.grid = (c.tiles, c.packs, c.batch) ∧ a.block = (256,1,1) ∧ a.cluster = (1,1,1) ∧ a.dyn = 0
  maps : a.maps = []
  rows : (a.arg 0).field 8 4 = c.queries
  tensors : ∀ i x, (i,x) ∈ [(0, Buffer.o), (1,.g)] →
    let w := a.arg i
    w.field 0 8 = c.base x ∧ w.field 24 8 = 128 ∧ w.field 32 8 = 1024*c.heads ∧
      w.field 40 8 = 512 ∧ w.field 48 8 = 1024*c.heads*c.queries
  lse : let w := a.arg 3
        w.field 0 8 = c.base .lse ∧ w.field 16 8 = c.queries ∧ w.field 24 8 = 4*c.queries ∧
          w.field 32 8 = 8*c.heads*c.queries
  outputs : c.scratch (a.arg 2) .dot ∧ c.scratch (a.arg 4) .log₂ ∧ c.scratch (a.arg 5) (.accum .q)

structure Main (a : KLaunch) : Prop where
  shape : a.grid = (2*c.pairs, c.packs, c.batch) ∧ a.block = (512,1,1) ∧ a.cluster = (2,1,1) ∧ a.dyn = 231424
  maps : a.maps = c.maps
  rows : (a.arg 0).field 0 4 = c.queries ∧ (a.arg 2).field 0 4 = c.keys
  stats : c.scratch (a.arg 5) .log₂ ∧ c.scratch (a.arg 6) .dot
  sums : c.scratch (a.arg 11) (.accum .q) ∧ c.scratch (a.arg 12) (.accum .v) ∧ c.scratch (a.arg 13) (.accum .k)
  exponent : a.arg 27 = 0x3e0293ee

def postScale : Grad → Nat | .v => 0x3f800000 | _ => 0x3db504f3

structure Finish (a : KLaunch) (x : Grad) : Prop where
  shape : a.grid = (if x = .q then c.tiles else (c.keys+127)/128, c.groups x, c.batch) ∧
    a.block = (128,1,1) ∧ a.cluster = (1,1,1) ∧ a.dyn = 32768
  maps : a.maps = []
  sums : let w := a.arg 0
         w.field 0 8 = c.base (.accum x) ∧ w.field 24 8 = c.plane (.accum x) ∧ w.field 32 8 = c.stride (.accum x)
  out : let w := a.arg 1
        w.field 0 8 = c.base (.result x) ∧ w.field 12 4 = c.rows x ∧ w.field 20 4 = 128 ∧
          w.field 24 8 = c.rows x * c.channels x * 128 ∧
          (if x = .q then w.field 32 8 = 128 ∧ w.field 40 8 = 1024*c.heads ∧ w.field 48 8 = 512
           else w.field 32 8 = 128*c.heads ∧ w.field 40 8 = 128)
  scale : a.arg 2 = postScale x

end Call

structure Invocation (c : Call) (a m q k v : Launched) : Prop where
  sizes : c.Sizes
  stream : a.prereqs = [] ∧ m.prereqs = [0] ∧ q.prereqs = [0,1] ∧ k.prereqs = [0,1,2] ∧ v.prereqs = [0,1,2,3]
  common : ∀ j ∈ [a,m,q,k,v], j.inFlight = [] ∧ j.device = 0 ∧ j.ℓ.arch = Env.b300 ∧
    j.memory = id ∧ j.multi = [] ∧ j.ℓ.allocs = a.ℓ.allocs
  memory : c.Memory a.ℓ
  pre : c.Prepare a.ℓ
  main : c.Main m.ℓ
  dq : c.Finish q.ℓ .q
  dk : c.Finish k.ℓ .k
  dv : c.Finish v.ℓ .v

def Contract (S : Launches) (ds : List KDecoded) : Prop :=
  ∃ c a m q k v, S.launches = [a,m,q,k,v] ∧ ds = [a.d,m.d,q.d,k.d] ∧ v.d = k.d ∧ Invocation c a m q k v

end Lachesis.Backward
