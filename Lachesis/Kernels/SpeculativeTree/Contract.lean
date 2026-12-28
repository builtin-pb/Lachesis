import Front.Prog
import Proofs.Kit.Host

/-! # The dense EAGLE verify call, SGLang 6d3b39e41e

References are to eagle_utils.py (E), eagle_info.py (I), multi_cta_verify_sampling.py
(P), multi_cta_verify_sampling.cuh (C) and the builder in include/sgl_kernel/speculative/eagle.cuh (T).
A call owns its inputs and outputs. The first three allocations survive on the forward stream. -/

namespace Lachesis.SpeculativeTree
open Front

/-- Local node numbers, with node 0 the context. The row at p predicts *after* p.
The order of a list is the order of the sibling links. -/
structure Tree where
  children : Nat → List Nat
  token : Nat → Nat
  prob : Nat → Nat → Nat

/-- T:71–104,159–191. A pruned tree may leave unused nodes. No assumption
about distinct token *values* is needed for memory safety. -/
structure Tree.Valid (t : Tree) (n v : Nat) : Prop where
  once : ((List.range n).flatMap t.children).Nodup
  acyclic : ∃ rank : Nat → Nat, ∀ p < n, ∀ i ∈ t.children p, 0 < i ∧ i < n ∧ rank p < rank i ∧ t.token i < v

/-- The fourteen views in ABI order through meta, then the two chunk
arrays and the final coin. Word widths are in bytes. -/
inductive Tensor
  | predict | path | count | candidate | index | child | sibling | coins
  | target | draft | metadata | sums | valid | finalCoin
  deriving DecidableEq

def Tensor.width : Tensor → Nat
  | .candidate | .index | .child | .sibling | .metadata => 8
  | _ => 4

structure Batch where
  size : Nat
  nodes : Nat
  depth : Nat
  vocab : Nat
  single : Nat
  acc : Nat
  ptr : Tensor → Nat
  tree : Nat → Tree
  /-- Columns 0 through nodes - 1 are walk coins, column nodes the separate final draw. -/
  coin : Nat → Nat → Nat

namespace Batch

def rows (x : Batch) := x.size * x.nodes
def chunks (x : Batch) := (x.vocab + 4095) / 4096

/-- C:300–329 and P:34–50,113–123. Reserve even the cache tails. -/
def length (x : Batch) : Tensor → Nat
  | .predict | .candidate | .index | .child | .sibling | .coins => x.rows
  | .path => x.size * x.depth
  | .count | .finalCoin => x.size
  | .target | .draft => x.rows * x.vocab
  | .metadata => 3 * 1024
  | .sums => 2 * 1024 * 512
  | .valid => 1024 * 512

def bytes (x : Batch) (a : Tensor) := a.width * x.length a
def addr (x : Batch) (a : Tensor) (i : Nat) := x.ptr a + a.width * i
def row (x : Batch) (b p : Nat) := b * x.nodes + p
def cell (x : Batch) (b p k : Nat) := x.row b p * x.vocab + k

/-- C:353–397. The three ordered argument lists, including the batch
parameter of final and the E-bound-store prediction count `x.rows` from `bs * draft`. -/
def walkArgs (x : Batch) :=
  [x.ptr .predict, x.ptr .path, x.ptr .count, x.ptr .candidate, x.ptr .index,
   x.ptr .child, x.ptr .sibling, x.ptr .coins, x.ptr .target, x.ptr .draft,
   x.ptr .metadata, x.size, x.depth, x.nodes, x.vocab, x.single, x.acc]

def chunkArgs (x : Batch) :=
  [x.ptr .target, x.ptr .draft, x.ptr .metadata, x.ptr .sums, x.ptr .valid,
   x.size, x.depth, x.vocab]

def finalArgs (x : Batch) :=
  [x.ptr .predict, x.ptr .finalCoin, x.ptr .target, x.ptr .draft, x.ptr .metadata,
   x.ptr .sums, x.ptr .valid, x.size, x.depth, x.vocab, x.chunks, x.rows]

/-- P:37–45. The cache has its full capacity even for a one-request batch. -/
def scratch (x : Batch) : List (Nat × Nat) :=
  [Tensor.metadata, .sums, .valid].map fun a => (x.ptr a, x.bytes a)

/-- T:74–104. Only sibling links of actual children are followed. -/
def Links (x : Batch) (k : KLaunch) (b : Nat) : Nat → List Nat → Prop
  | a, [] => k.Holds a 8 (2^64 - 1)
  | a, i :: more => k.Holds a 8 i ∧ x.Links k b (x.addr .sibling (x.row b i)) more

/-- Values of the input views before the walk. The tree and coins are
arguments of the mathematical experiment and must name the actual words. -/
structure Inputs (x : Batch) (k : KLaunch) : Prop where
  -- P:74–91, C:324–335. The width of accept_index comes from I:53–57, E:936–942.
  batch : 0 < x.rows ∧ x.rows ≤ 1024
  width : 128000 ≤ x.vocab ∧ 4 ∣ x.vocab ∧ x.chunks ≤ 512
  -- C:339,64,84. The last request can use at most min(depth,nodes) entries.
  depth : 0 < x.depth ∧ x.depth < 2^32 ∧
    (x.size - 1) * x.depth + min x.depth x.nodes ≤ 2^32
  -- C:329–332,367–371. FP32 bits after the host casts and clamps.
  thresholds : Float.f32.ord x.single ∈ Set.Icc 0 0x3f800000 ∧
    0x3089705f ≤ x.acc ∧ x.acc ≤ 0x3f800000
  -- E:309,361–378,851,1079–1111,1311–1334 and P:34–46. Disjoint views may share an allocation.
  buffers : ∀ a, x.ptr a ≠ 0 ∧ a.width ∣ x.ptr a ∧ k.Buffer (x.ptr a) (x.bytes a)
  vectors : 16 ∣ x.ptr .target ∧ 16 ∣ x.ptr .draft
  separate : ∀ a b, a ≠ b → Apart (x.ptr a) (x.bytes a) (x.ptr b) (x.bytes b)
  cache : (k.allocs.take 3).map (fun a => (a.base, a.size)) = x.scratch
  -- E:1079–1111,1316–1334. No hypothesis on any probability bit or on old scratch.
  written : ∀ a ∈ [Tensor.target, .coins, .finalCoin], k.Written (x.ptr a) (x.bytes a)
  target : ∀ b < x.size, ∀ i < x.nodes, ∀ z < x.vocab,
    (x.tree b).prob i z = k.word (x.addr .target (x.cell b i z))
  zero : ∀ i < x.rows * x.vocab, k.Holds (x.addr .draft i) 4 0
  predict : ∀ i < x.rows, k.Holds (x.addr .predict i) 4 0
  path : ∀ i < x.size * x.depth, k.Holds (x.addr .path i) 4 (2^32 - 1)
  -- E:267–276,309,361–378,1134–1138 and T:71–104.
  trees : ∀ b < x.size, (x.tree b).Valid x.nodes x.vocab
  indices : ∀ i < x.rows, k.Holds (x.addr .index i) 8 i
  children : ∀ b < x.size, ∀ p < x.nodes,
    x.Links k b (x.addr .child (x.row b p)) ((x.tree b).children p)
  labels : ∀ b < x.size, ∀ p < x.nodes, ∀ i ∈ (x.tree b).children p,
    k.Holds (x.addr .candidate (x.row b i)) 8 ((x.tree b).token i)
  -- E:600–645,1123–1140. Safety and exact results do not use independence.
  coins : ∀ b < x.size, ∀ i < x.nodes, x.coin b i = k.word (x.addr .coins (x.row b i))
  finalCoin : ∀ b < x.size, x.coin b x.nodes = k.word (x.addr .finalCoin b)

end Batch

/-- P:26–46. Only allocations 0,1,2 persist. Recycled addresses for fresh
tensors (including zeros_like) start new lifetimes. -/
def memory (j i : Nat) := if i < 3 then i else 3 + Nat.pair j (i - 3)

/-- A triple starting at launch 3j. P:26–30, C:341–397 and utils.cuh:415–461.
The stream permits both dependent grids to start early. Launches.Admits
requires all in-flight ancestors of final in its own in-flight list. -/
structure Call (x : Batch) (j : Nat) (a b c : Launched) : Prop where
  device : ∀ g ∈ [a,b,c], g.device = 0 ∧ g.ℓ.arch = Env.b300 ∧ g.multi = [] ∧ g.ℓ.maps = []
  ordinary : ∀ g ∈ [a,b,c], g.ℓ.cluster = (1,1,1) ∧ g.memory = memory j ∧ g.ℓ.allocs = a.ℓ.allocs
  stream : ∀ g ∈ [a,b,c], g.prereqs = List.range (3*j)
  pdl : a.inFlight = [] ∧ b.inFlight = [3*j] ∧ c.inFlight = [3*j,3*j+1]
  walk : a.ℓ.grid = ((x.size+31)/32,1,1) ∧ a.ℓ.block = (32,1,1) ∧ a.ℓ.dyn = 0 ∧ a.ℓ.args = x.walkArgs
  chunk : b.ℓ.grid = (x.chunks,x.size,1) ∧ b.ℓ.block = (1024,1,1) ∧ b.ℓ.dyn = 2080 ∧ b.ℓ.args = x.chunkArgs
  final : c.ℓ.grid = (x.size,1,1) ∧ c.ℓ.block = (1024,1,1) ∧ c.ℓ.dyn = 2080 ∧ c.ℓ.args = x.finalArgs
  inputs : x.Inputs a.ℓ

/-- Any nonempty sequence on the worker stream. Launches.Admits supplies
nonemptiness, bounds on arguments and allocations, and initial byte agreement. -/
def Stream (S : Launches) (ds : List KDecoded) (n : Nat) (calls : Nat → Batch) : Prop :=
  S.launches.length = 3*n ∧ ∀ j < n, (calls j).scratch = (calls 0).scratch ∧
    ∃ a b c, S.launches[3*j]? = some a ∧ S.launches[3*j+1]? = some b ∧
      S.launches[3*j+2]? = some c ∧ ds = [a.d,b.d,c.d] ∧ Call (calls j) j a b c

def Contract (S : Launches) (ds : List KDecoded) : Prop := ∃ n calls, Stream S ds n calls

end Lachesis.SpeculativeTree
