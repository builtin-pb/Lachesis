import Front.Prog
import Proofs.Kit.Host

/-! # One DeepSeek-V3 routing call on one B300

The gate has supplied logits. FlashInfer launches the selection grid and then a single
cluster that may start early. See host.md for each field and allocation. -/

namespace Lachesis.Router
open Front

/-- The gate's storage format. With BF16 logits the host defers the scale to after the experts. -/
inductive Gate | fp32 | bf16
  deriving DecidableEq

def Gate.width : Gate → Nat | .fp32 => 4 | .bf16 => 2
def Gate.scale : Gate → Nat | .fp32 => 0x40200000 | .bf16 => 0x3f800000

def field (k : KLaunch) (off width : Nat) : Nat := (k.arg 0).field off width
def rows (k : KLaunch) : Nat := field k 96 4
def tile (k : KLaunch) : Nat := field k 108 4

/-- The host budgets one tile per occupied expert, then a tile per further full tile of routes. -/
def capacity (k : KLaunch) : Nat :=
  let x := 8 * rows k
  let b := min x 256
  b + (x - b) / tile k

/-- Live buffers, named by the fields of the first launch. The cluster drops the scratch pointer. -/
inductive Arr
  | scratch | padded | placeOf | tokenAt | batch | limit | tiles | weight | logits | packed | bias
  deriving DecidableEq

def Arr.offset : Arr → Nat
  | scratch => 8 | padded => 16 | placeOf => 24 | tokenAt => 40 | batch => 48 | limit => 56
  | tiles => 64 | weight => 72 | logits => 88 | packed => 168 | bias => 176

def Arr.addr (k : KLaunch) (x : Arr) : Nat := field k x.offset 8

def Arr.width (g : Gate) : Arr → Nat
  | weight => 2 | logits => g.width | _ => 4

def Arr.length (k : KLaunch) : Arr → Nat
  | scratch => 512 | padded | tiles => 1 | placeOf | weight | packed => 8 * rows k
  | tokenAt => capacity k * tile k + 1 | batch | limit => capacity k
  | logits => 256 * rows k | bias => 256

def Arr.bytes (g : Gate) (k : KLaunch) (x : Arr) : Nat := x.width g * x.length k

/-- The two instantiations share the parameter layout. Padding and the unused tail of
the host's allocation, if any, are unconstrained. -/
structure Params (g : Gate) (a k : KLaunch) (first : Bool) : Prop where
  flags : field k 0 1 = 1 ∧ field k 1 1 = 1
  pointers : ∀ x : Arr, x.addr k = if x = .scratch ∧ first = false then 0 else x.addr a
  absent : ∀ off ∈ [32, 80, 144, 160], field k off 8 = 0
  shape : rows k = rows a ∧ field k 100 4 = 256
  padding : field k 104 4 = field a 104 4 ∧ tile k = tile a
  localExperts : field k 112 4 = 0 ∧ field k 116 4 = 0 ∧ field k 120 4 = 256
  sharedExperts : field k 124 4 = 0 ∧ field k 128 4 = 0 ∧ field k 132 4 = rows a
  slots : field k 136 4 = 8 ∧ field k 152 1 = 0
  biasType : field k 184 4 = 0x102008
  groups : field k 188 4 = 8 ∧ field k 192 4 = 32 ∧ field k 196 4 = 4
  divide : field k 200 4 = 8 ∧ field k 204 4 = 0x80000001 ∧ field k 208 4 = 2 ∧ field k 212 4 = 1
  normalize : field k 216 4 = g.scale ∧ field k 220 4 = 0x1e3ce508

/-- Host facts only. In particular there is no condition on any score, bias, winner or count. -/
structure Call (g : Gate) (a b : Launched) : Prop where
  stream : a.prereqs = [] ∧ a.inFlight = [] ∧ b.prereqs = [] ∧ b.inFlight = [0]
  device : ∀ j ∈ [a, b], j.device = 0 ∧ j.ℓ.arch = Env.b300 ∧ j.multi = [] ∧ j.memory = id
  blocks : ∀ j ∈ [a, b], j.ℓ.block = (256, 1, 1) ∧ j.ℓ.dyn = 0 ∧ j.ℓ.maps = []
  main : a.ℓ.grid = (rows a.ℓ, 1, 1) ∧ a.ℓ.cluster = (1, 1, 1)
  cluster : b.ℓ.grid = (8, 1, 1) ∧ b.ℓ.cluster = (8, 1, 1)
  tokens : 1 ≤ rows a.ℓ ∧ rows a.ℓ ≤ 256
  tactic : 3 ≤ field a.ℓ 104 4 ∧ field a.ℓ 104 4 ≤ 7 ∧ tile a.ℓ = 2 ^ field a.ℓ 104 4
  selectArgs : Params g a.ℓ a.ℓ true
  clusterArgs : Params g a.ℓ b.ℓ false
  same : b.ℓ.allocs = a.ℓ.allocs
  arrays : ∀ x : Arr, x.addr a.ℓ ≠ 0 ∧ x.width g ∣ x.addr a.ℓ ∧ a.ℓ.Buffer (x.addr a.ℓ) (x.bytes g a.ℓ)
  separate : ∀ x y : Arr, x ≠ y → Apart (x.addr a.ℓ) (x.bytes g a.ℓ) (y.addr a.ℓ) (y.bytes g a.ℓ)
  given : ∀ x ∈ [Arr.logits, .bias], a.ℓ.Written (x.addr a.ℓ) (x.bytes g a.ℓ)

def Contract (g : Gate) (S : Launches) (ds : List KDecoded) : Prop :=
  ∃ a b, S.launches = [a, b] ∧ ds = [a.d, b.d] ∧ Call g a b

end Lachesis.Router
