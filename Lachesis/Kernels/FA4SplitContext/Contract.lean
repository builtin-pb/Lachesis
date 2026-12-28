import Front.Prog
import Kernels.FA4Causal.Contract

/-! # DeepSeek-V3 context attention on one B300 rank

The host gives two cumulative length arrays and room for `splits` pieces. The
counts actually used, the initial semaphore value, the tensor-map scratch and
both partial tensors are all outputs. Nothing constrains their initial bytes.
See host.md for the source lines and the scope of this build. -/

namespace Lachesis.FA4SplitContext
open Front

inductive Buffer
  | q | k | v | cuQ | cuK | counter | blocks | counts | maps | part | logs | out | lse
  deriving DecidableEq

/-- One packed context chunk. The endpoints include the leading zero. -/
structure Call where
  batch : Nat
  q : Nat → Nat
  k : Nat → Nat
  base : Buffer → Nat

namespace Call
variable (c : Call)

def queries := c.q c.batch
def keys := c.k c.batch
def nq (b : Nat) := c.q (b+1) - c.q b
def nk (b : Nat) := c.k (b+1) - c.k b
def longest (n : Nat → Nat) := ((List.range c.batch).map n).foldl max 0
def tiles := c.batch * ((c.longest c.nq + 255) / 256)
def splits := 148 / (16 * c.tiles)
def grid := min 148 (16 * c.splits * ((c.queries + 255 * c.batch) / 256))
def slots := max ((c.queries / 128 + 2 * c.batch + 1) * 16 * c.splits) 296 + 8

/-- V starts 256 bytes inside the projection. Leave out its last missing gap. -/
def bytes : Buffer → Nat
  | .q => 6144 * c.queries
  | .k => 6144 * c.keys
  | .v => 8192 * c.keys - 256
  | .cuQ | .cuK => 4 * (c.batch + 1)
  | .counter => 4
  | .blocks | .counts => 4 * c.batch
  | .maps => 128 * c.slots
  | .part => 8192 * c.queries * c.splits
  | .logs => 64 * c.queries * c.splits
  | .out => 4096 * c.queries
  | .lse => 64 * c.queries

def alignment : Buffer → Nat
  | .maps => 128
  | .q | .k | .v | .part => 16
  | .out => 8
  | _ => 4

def row (x : Buffer) (r h : Nat) :=
  c.base x + if x = .v then 8192 * r + 512 * h else 6144 * r + 384 * h

/-- A copy is one 64-column strip, swizzled in 128 bytes. -/
def view (x : Buffer) (n : Nat) : Tmap :=
  { base := c.base x
    axes := [⟨if x = .v then 128 else 192, 2, 64, 1⟩,
             ⟨n, if x = .v then 8192 else 6144, if x = .q then 128 else 64, 1⟩,
             ⟨16, if x = .v then 512 else 384, 1, 1⟩]
    span := 128, atom := 16 }

def maps : List (Nat × Tmap) :=
  [c.view .q c.queries, c.view .k c.keys, c.view .v c.keys].zipIdx.map
    fun (m, i) => (paramGeneric + 2^18 * (i + 10), m)

end Call

structure Host (c : Call) (p f a : Launched) : Prop where
  stream : p.prereqs = [] ∧ f.prereqs = [0] ∧ a.prereqs = [0, 1]
  device : ∀ j ∈ [p, f, a], j.inFlight = [] ∧ j.device = 0 ∧ j.ℓ.arch = Env.b300 ∧
    j.multi = [] ∧ j.memory = id ∧ j.ℓ.cluster = (1,1,1)
  same : f.ℓ.allocs = p.ℓ.allocs ∧ a.ℓ.allocs = p.ℓ.allocs
  prepare : p.ℓ.grid = (1,1,1) ∧ p.ℓ.block = (32,1,1) ∧ p.ℓ.dyn = 4 ∧ p.ℓ.maps = []
  forward : f.ℓ.grid = (c.grid,1,1) ∧ f.ℓ.block = (512,1,1) ∧ f.ℓ.dyn = 232448
  combine : a.ℓ.grid = ((16 * c.queries + 7 * c.batch) / 8,1,1) ∧
    a.ℓ.block = (256,1,1) ∧ a.ℓ.dyn = 17536 ∧ a.ℓ.maps = []
  selection : 0 < c.batch ∧ 128 < c.longest c.nq ∧ 8065 ≤ c.longest c.nk ∧
    c.tiles ≤ 4 ∧ c.keys ≤ 65536
  lengths : c.q 0 = 0 ∧ c.k 0 = 0 ∧ ∀ b < c.batch, c.q b < c.q (b+1) ∧ c.k b < c.k (b+1)
  offsets : ∀ b ≤ c.batch,
    p.ℓ.word (c.base .cuQ + 4*b) = c.q b ∧ p.ℓ.word (c.base .cuK + 4*b) = c.k b
  arrays : ∀ x, Call.alignment x ∣ c.base x ∧ p.ℓ.Buffer (c.base x) (c.bytes x)
  separate : ∀ x y, x ≠ y → Apart (c.base x) (c.bytes x) (c.base y) (c.bytes y)
  given : ∀ x ∈ [Buffer.cuQ, .cuK, .q, .k], p.ℓ.Written (c.base x) (c.bytes x)
  values : ∀ r < c.keys, ∀ h < 16, p.ℓ.Written (c.row .v r h) 256
  maps : f.ℓ.maps = c.maps
  /-- A valid map for every shortened V extent has a representation.
  No assumption on the bits chosen by any instruction. -/
  encodable : ∀ b < c.batch, ∃ y < 2^1024, f.ℓ.mapOf y = some (c.view .v (c.k (b+1)))
  schedulerArgs :
    let u := p.ℓ.arg
    u 2 = 0 ∧ (u 3).field 0 8 = c.base .cuQ ∧ (u 4).field 0 8 = c.base .cuK ∧
    u 5 = c.batch ∧ u 6 = 148 ∧ u 7 = c.splits ∧
    FA4Causal.Divides (u 8) 128 ∧ FA4Causal.Divides (u 10) 64 ∧
    (u 12).field 0 8 = c.base .counter ∧ (u 13).field 0 8 = c.base .blocks ∧
    (u 14).field 0 8 = c.base .counts
  forwardArgs :
    let u := f.ℓ.arg
    (u 3).field 0 8 = c.base .v ∧ (u 3).field 8 4 = 128 ∧ (u 3).field 12 4 = c.keys ∧
    (u 3).field 16 4 = 16 ∧ (u 3).field 24 8 = 4096 ∧ (u 3).field 32 8 = 256 ∧
    (u 4).field 0 8 = c.base .maps ∧ (u 4).field 8 4 = c.slots ∧
    (u 4).field 12 4 = 16 ∧ (u 4).field 16 8 = 16 ∧
    (u 5).field 0 8 = c.base .part ∧ (u 5).field 8 4 = c.queries ∧
    (u 5).field 24 8 = 2048 ∧ (u 5).field 32 8 = 128 ∧ (u 5).field 40 8 = 2048*c.queries ∧
    (u 6).field 0 8 = c.base .logs ∧ (u 6).field 8 4 = c.queries ∧
    (u 6).field 24 8 = c.queries ∧ (u 6).field 32 8 = 16*c.queries ∧
    (u 7).field 0 8 = c.base .cuQ ∧ (u 8).field 0 8 = c.base .cuK ∧
    u 12 = 0x3e47c895 ∧ u 16 = 16 ∧ u 17 = c.batch ∧ u 18 = c.splits ∧
    (u 20).field 0 8 = c.base .cuQ ∧ (u 21).field 0 8 = c.base .counts ∧ u 22 = c.base .counter
  combineArgs :
    let u := a.ℓ.arg
    (u 0).field 0 8 = c.base .part ∧ (u 0).field 16 4 = 16 ∧ (u 0).field 24 8 = 2048 ∧
    (u 0).field 32 8 = 2048*c.queries ∧ (u 0).field 40 8 = 128 ∧
    (u 1).field 0 8 = c.base .logs ∧ (u 1).field 24 8 = 16*c.queries ∧ (u 1).field 32 8 = c.queries ∧
    (u 2).field 0 8 = c.base .out ∧ (u 2).field 8 4 = c.queries ∧ (u 2).field 12 4 = 16 ∧
    (u 2).field 16 8 = 2048 ∧ (u 2).field 24 8 = 128 ∧
    (u 3).field 0 8 = c.base .lse ∧ (u 3).field 8 4 = c.queries ∧ (u 3).field 12 4 = 16 ∧
    (u 3).field 16 8 = c.queries ∧ (u 4).field 0 8 = c.base .cuQ ∧
    (u 5).field 0 8 = c.base .counts ∧ u 11 = c.batch ∧ (u 13).field 0 8 = c.base .cuQ

def Contract (S : Launches) (ds : List KDecoded) : Prop :=
  ∃ c p f a, S.launches = [p, f, a] ∧ ds = [p.d, f.d, a.d] ∧ Host c p f a

end Lachesis.FA4SplitContext
