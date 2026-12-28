import Kernels.GemmListener.Text
import Proofs.Kit.Host
import Proofs.Kit.Sample

/-!
# A layer's matrix product in FP8: the claim

`kernel.ptx` multiplies the tokens of a step (`M` rows of `K` FP8 numbers) by a layer's weight (`N` columns of as many), scales each result by its row's and its column's scale, and writes it as bf16. The result is cut into squares of 256 by 256. **A cluster of four blocks does one square at a time**: its first is the one at the cluster's place in the grid; then its first block asks the GPU for the square of a cluster that has not started yet, and all four go on with that one, until none is left. In a cluster the blocks 0 and 1 are a pair, and 2 and 3; a pair does 256 rows by 128 columns, each block 128 rows, and shares its multiplies.

In a block of 256 threads the warps have roles. Warp 0 of a pair's first block starts the multiplies for both. Warp 1 of the cluster's first block asks for squares. Warp 2 loads 128 numbers of each row and column at a time, into eight stages of shared memory in turn: its own block's columns; and a half of the rows, which are the same for blocks 0 and 2, and for 1 and 3, so that each half goes to both. Who loads a stage anew must know that the last loads have landed. In a pair's first block warp 0, which waits for them, says so with its multiplies' end. In the second a thread of warp 3 listens: it waits until a stage of its own block is full, then tells the two blocks that load it, and the pair's first, which starts the multiplies. Warps 4 to 7 read the finished sums from Tensor Memory, four stages of 128 columns in turn, scale them and store them. All this is held together by `mbarrier`s, in this block's shared memory or another's.

`Contract` is what the host gives, `sample` a launch of the size of one call of vLLM's, and `claim` (`Claim.lean`) the theorem: on every launch that the contract admits the kernel is safe, and some run of it comes to its end. `host.md` names the host's line for each clause. Whatever the contract does not name is free: the numbers and the scales, what the output held before, where the five arrays are, and the fields of the parameter that the kernel never reads. What the kernel computes is stated in `Computes.lean` and proved in `Results.lean`.
-/

namespace Lachesis.GemmListener
open Front

section
variable (k : KLaunch)

/-- The `n` bytes at `off` of the kernel's one parameter, a block of 2,048 bytes, as a number. -/
def field (off n : Nat) : Nat := (k.arg 0).field off n

/-- Rows (tokens), columns (the layer's outputs), and the terms of each sum (its inputs). -/
def M : Nat := field k 4 4
def N : Nat := field k 8 4
def K : Nat := field k 12 4

/-! ## The five arrays -/

/-- The tokens, row by row; the weight, column by column; the result, row by row; and the scales of the tokens and of the weight, in f32. -/
inductive Arr | tokens | weight | out | tokenScale | weightScale
  deriving DecidableEq

/-- Where the field at `off` lies in memory: the parameter begins `2 ^ 18` bytes behind the start of its window. -/
def place (off : Nat) : Nat := paramGeneric + 2 ^ 18 + off

/-- Where an array begins: three are given by tensor maps, the scales by their addresses. -/
def Arr.addr : Arr → Nat
  | tokens => ((k.maps.lookup (place 128)).map (·.base)).getD 0
  | weight => ((k.maps.lookup (place 384)).map (·.base)).getD 0
  | out => ((k.maps.lookup (place 1664)).map (·.base)).getD 0
  | tokenScale => field k 1280 8
  | weightScale => field k 1296 8

/-- How many scales there are: one for each row, or one for all; one for each column, or one for all. -/
def tokenScales : Nat := if field k 1288 1 = 1 then M k else 1
def weightScales : Nat := if field k 1304 1 = 1 then N k else 1

/-- An array's bytes. -/
def Arr.size : Arr → Nat
  | tokens => M k * K k | weight => N k * K k | out => 2 * (M k * N k) | tokenScale => 4 * tokenScales k | weightScale => 4 * weightScales k

/-- The map of an FP8 array of `lines` lines of `K` numbers: 128 numbers of 64 lines at a time. -/
def operandMap (base lines : Nat) : Tmap :=
  { base, axes := [⟨K k, 1, 128, 1⟩, ⟨lines, K k, 64, 1⟩, ⟨1, 0, 1, 1⟩], span := 128, atom := 16 }

/-- The map of the result: 32 numbers of 128 rows at a time. -/
def outMap (base : Nat) : Tmap :=
  { base, axes := [⟨N k, 2, 32, 1⟩, ⟨M k, 2 * N k, 128, 1⟩, ⟨1, 0, 1, 1⟩], span := 64, atom := 16 }

/-- **The six maps**, each at its place: the tokens' and the weight's, both again for another shape of cluster, which this kernel does not use; and the result's, first as an array to add, which it does not do, then as the array to store. -/
def six (tokens weight out : Nat) : List (Nat × Tmap) :=
  [(place 128, operandMap k tokens (M k)), (place 384, operandMap k weight (N k)), (place 640, operandMap k tokens (M k)), (place 896, operandMap k weight (N k)),
    (place 1408, outMap k out), (place 1664, outMap k out)]

/-! ## The grid -/

/-- The squares of 256 by 256, down and across: a cluster for each. -/
def down : Nat := (M k + 255) / 256
def across : Nat := (N k + 255) / 256

/-- Whether the grid is turned, so that its first axis runs across the result: where there are no more squares across than down, unless its second axis, twice the squares down, would then be longer than the 65,535 that a grid may be. -/
def turned : Prop := across k ≤ down k ∧ 2 * down k ≤ 65535
instance : Decidable (turned k) := by unfold turned; infer_instance

/-! ## The contract -/

/-- **What the host gives.** -/
structure Contract : Prop where
  /-- A B300; 256 threads a block; clusters of two by two blocks. -/
  arch : k.arch = Env.b300
  block : k.block = (256, 1, 1)
  cluster : k.cluster = (2, 2, 1)
  /-- The shared memory that the kernel lays out itself. -/
  dyn : k.dyn = 230400
  /-- vLLM runs this kernel for more than 256 rows, others for fewer; and a size is an `int`. -/
  rows : 256 < M k ∧ M k < 2 ^ 31
  columns : 0 < N k ∧ N k < 2 ^ 31 ∧ 16 ∣ N k
  depth : 0 < K k ∧ 16 ∣ K k
  /-- Each array fits a B300's memory, 275,040 MiB. -/
  room : ∀ x : Arr, x.size k ≤ 275040 * 2 ^ 20
  /-- Four blocks for each square. -/
  grid : k.grid = if turned k then (2 * across k, 2 * down k, 1) else (2 * down k, 2 * across k, 1)
  /-- What the kernel reads of the scheduler's fields: how to divide by a cluster's two blocks each way (divisor, multiplier, shift); 0 for an order of the squares other than row by row, which vLLM does not ask for; and whether the grid is turned. -/
  halves : ∀ off ∈ [1932, 1944], field k off 4 = 2 ∧ field k (off + 4) 4 = 2 ^ 31 ∧ field k (off + 8) 4 = 0
  swizzle : field k 1956 4 = 0
  order : field k 1968 4 = if turned k then 1 else 0
  /-- The maps, and no other. -/
  maps : k.maps = six k (Arr.tokens.addr k) (Arr.weight.addr k) (Arr.out.addr k)
  /-- Whether each row has a scale of its own, and whether each column has: a `bool` each. -/
  each : field k 1288 1 ≤ 1 ∧ field k 1304 1 ≤ 1
  /-- The arrays are in memory, at multiples of 16 bytes, the scales at multiples of 4. All but the result are written, and none of those shares a byte with it. -/
  aligned : (∀ x ∈ [Arr.tokens, .weight, .out], 16 ∣ x.addr k) ∧ ∀ x ∈ [Arr.tokenScale, .weightScale], 4 ∣ x.addr k
  output : k.Buffer (Arr.out.addr k) (Arr.out.size k)
  written : ∀ x : Arr, x ≠ .out → k.Written (x.addr k) (x.size k)
  apart : ∀ x : Arr, x ≠ .out → Apart (x.addr k) (x.size k) (Arr.out.addr k) (Arr.out.size k)

end

/-! ## One call -/

/-- Where a driver may put the five arrays. -/
def spots : Arr → Nat
  | .tokens => 0x7fe93d200000 | .weight => 0x7fe940000000 | .out => 0x7fe946000000 | .tokenScale => 0x7fe94a000000 | .weightScale => 0x7fe94a200000

/-- The parameter's numbers but for the maps, each with its offset. -/
def numbers : List (Nat × Nat) :=
  [(4, 2048), (8, 10240), (12, 8192), (16, 1), (1280, spots .tokenScale), (1288, 1), (1296, spots .weightScale), (1304, 1),
    (1920, 8), (1924, 40), (1928, 1), (1932, 2), (1936, 2 ^ 31), (1944, 2), (1948, 2 ^ 31)]

/-- **A launch of the size of a prefill step of vLLM's with Llama-3.1-70B in FP8**: one request of 2,048 tokens at the layer that makes queries, keys and values, 8,192 inputs and 10,240 outputs. Its numbers are synthetic: every token and every weight is 1, and all scales are one small number, where the quantizer would give each row a number of the largest magnitude. The bits that stand for a map are its number in the list. -/
def sample : KLaunch :=
  let operand (base lines : Nat) : Tmap := { base, axes := [⟨8192, 1, 128, 1⟩, ⟨lines, 8192, 64, 1⟩, ⟨1, 0, 1, 1⟩], span := 128, atom := 16 }
  let result : Tmap := { base := spots .out, axes := [⟨10240, 2, 32, 1⟩, ⟨2048, 20480, 128, 1⟩, ⟨1, 0, 1, 1⟩], span := 64, atom := 16 }
  let maps : List (Nat × Tmap) := [(128, operand (spots .tokens) 2048), (384, operand (spots .weight) 10240), (640, operand (spots .tokens) 2048),
    (896, operand (spots .weight) 10240), (1408, result), (1664, result)]
  { grid := (16, 80, 1), block := (256, 1, 1), cluster := (2, 2, 1), dyn := 230400, arch := Env.b300, leader := fun _ _ _ => 0, policy := fun _ => false
    args := [((numbers ++ maps.zipIdx.map fun p => (p.1.1, p.2)).map fun p => p.2 * 256 ^ p.1).sum]
    allocs := [⟨spots .tokens, 2048 * 8192, fun _ => some 0x38⟩, ⟨spots .weight, 10240 * 8192, fun _ => some 0x38⟩, ⟨spots .out, 2 * (2048 * 10240), fun _ => none⟩,
      ⟨spots .tokenScale, 4 * 2048, fun _ => some 0x38⟩, ⟨spots .weightScale, 4 * 10240, fun _ => some 0x38⟩]
    maps := maps.map fun (off, m) => (place off, m)
    mapOf := fun x => (maps[x]?).map (·.2) }

theorem sample_addr (x : Arr) : x.addr sample = spots x := by cases x <;> decide +kernel

theorem sample_contract : Contract sample where
  arch := rfl
  block := rfl
  cluster := rfl
  dyn := rfl
  rows := by decide +kernel
  columns := by decide +kernel
  depth := by decide +kernel
  room x := by cases x <;> decide +kernel
  grid := by decide +kernel
  halves := by decide +kernel
  swizzle := by decide +kernel
  order := by decide +kernel
  maps := by decide +kernel
  each := by decide +kernel
  aligned := by decide +kernel
  output := by unfold KLaunch.Buffer; decide +kernel
  written x hx := by
    cases x
    · exact ⟨_, .head _, by decide +kernel, by decide +kernel, fun _ _ => rfl⟩
    · exact ⟨_, .tail _ (.head _), by decide +kernel, by decide +kernel, fun _ _ => rfl⟩
    · exact absurd rfl hx
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), by decide +kernel, by decide +kernel, fun _ _ => rfl⟩
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), by decide +kernel, by decide +kernel, fun _ _ => rfl⟩
  apart x hx := by unfold Apart; cases x <;> first | exact absurd rfl hx | decide +kernel

theorem sample_admits : ∃ d, decodeKernelText text = .ok d ∧ sample.Admits d :=
  ⟨_, text.decoded, KLaunch.admits_of_check (by decide +kernel)⟩

end Lachesis.GemmListener
