import Kernels.FA4Causal.Text
import Proofs.Kit.Host
import Proofs.Kit.Sample

/-!
# FlashAttention-4's causal forward pass on a B300: the contract, and one call

`kernel.ptx` computes attention with a causal mask, `softmax(Q Kᵀ / √D) V`, and each row's log-sum-exp, for a batch of sequences and their heads. It is what the host compiles from FlashAttention's source, with the edits of `source.patch`, for bf16, more than 128 query rows, as many key heads as query heads, and a call that needs the log-sum-exp, as every one with a gradient does; for others it compiles others (`host.md`). The work is cut into tiles of 256 query rows of one head of one sequence, a block of 512 threads for each. A block does not stop with its own tile: while it works on one it asks the GPU for a block that has not started (`clusterlaunchcontrol.try_cancel`), and if it is given one it does that block's tile next, until no block is left to give. A tile reads its queries once and then its keys and values, 128 rows at a time, from the diagonal down to row 0, through three stages of shared memory; one warp starts the matrix products on the tensor cores, eight warps turn scores into probabilities, four correct the running sums and write the log-sum-exp, and one stores the output.

`Contract` is what the host gives, `sample` one call, and `claim` (`Claim.lean`) the theorem: on every launch that the contract admits the kernel is safe, and some run of it comes to its end. `host.md` names the host's line for each clause. Whatever the contract does not name is free: the numbers in Q, K and V, the softmax scale (parameter 9), what the outputs held before, where the tensors are, the strides of Q, K and V, and the parameters that the kernel never reads. What the kernel computes is stated in `Exact.lean` and proved in `Results.lean`.
-/

namespace Lachesis.FA4Causal
open Front

/-! ## The call -/

/-- The three inputs: queries, keys and values. -/
inductive Input | q | k | v
  deriving DecidableEq

/-- **One call of `flash_attn_func`**: the sizes and the three tensors that the caller passes, the two outputs that the host allocates, and one number that it reckons. -/
structure Call where
  /-- Sequences in the batch, heads, and rows of Q (and so of the output) and of K and V in each. -/
  batches : Nat
  heads : Nat
  queries : Nat
  keys : Nat
  /-- Columns of Q and K, and of V and the output. -/
  dim : Nat
  dimV : Nat
  /-- Where an input begins, and the bytes from a row to the next, from a head to the next, from a sequence to the next. -/
  start : Input → Nat
  row : Input → Nat
  head : Input → Nat
  batch : Input → Nat
  /-- Where the output and the log-sum-exp begin. Both are packed: sequences, rows, heads, columns; and sequences, heads, rows. -/
  out : Nat
  lse : Nat
  /-- How many heads the scheduler takes together, one group after another: as many as have their keys and values in the L2 cache, or, where there are few tiles, all. -/
  group : Nat

namespace Call
variable (c : Call)

def rows : Input → Nat | .q => c.queries | .k | .v => c.keys
def cols : Input → Nat | .q | .k => c.dim | .v => c.dimV

/-- Tiles of a head: 256 query rows each, the last one perhaps fewer. -/
def blocks : Nat := (c.queries + 255) / 256
/-- The heads of all sequences. -/
def pairs : Nat := c.batches * c.heads

/-- Row `r` of an input, of head `h` of sequence `b`. -/
def rowAt (x : Input) (r h b : Nat) : Nat := c.start x + r * c.row x + h * c.head x + b * c.batch x

/-- The bytes of the output, two to a number, and of the log-sum-exp, four to a number. -/
def outSize : Nat := c.batches * (c.queries * (c.heads * (2 * c.dimV)))
def lseSize : Nat := c.batches * (c.heads * (c.queries * 4))

/-- A tensor map of 16-bit numbers. One copy takes 64 columns of 128 rows of one head, 16 KiB, swizzled within 128 bytes. -/
def view (base cols rows row head batch : Nat) : Tmap :=
  { base, axes := [⟨cols, 2, 64, 1⟩, ⟨rows, row, 128, 1⟩, ⟨c.heads, head, 1, 1⟩, ⟨c.batches, batch, 1, 1⟩], span := 128, atom := 16 }

/-- **The four maps**, of Q, K, V and the output. -/
def maps : List Tmap :=
  [Input.q, .k, .v].map (fun x => c.view (c.start x) (c.cols x) (c.rows x) (c.row x) (c.head x) (c.batch x)) ++
    [c.view c.out c.dimV c.queries (c.heads * (2 * c.dimV)) (2 * c.dimV) (c.queries * (c.heads * (2 * c.dimV)))]

/-- The maps at their places: parameters 5 to 8, which lie `2 ^ 18` bytes apart. -/
def placed : List (Nat × Tmap) := c.maps.zipIdx.map fun (m, i) => (paramGeneric + 2 ^ 18 * (i + 6), m)

end Call

/-! ## The contract -/

/-- **A divider for `d`**: 12 bytes, the divisor, a multiplier and two shifts, by which the kernel divides without a division: the quotient of every number below `2 ^ 31` comes out right. -/
def Divides (a d : Nat) : Prop :=
  a.field 0 4 = d ∧ ∀ n < 2 ^ 31, let t := n * a.field 4 4 / 2 ^ 32; (t + (n - t) / 2 ^ a.field 8 1) / 2 ^ a.field 9 1 = n / d

/-- **What the host gives.** -/
structure Contract (k : KLaunch) (c : Call) : Prop where
  /-- A B300, for which this text is compiled. -/
  arch : k.arch = Env.b300
  /-- A block for every tile: along x the tiles of a head, along y the heads, along z the sequences. 512 threads a block, each block a cluster of its own. -/
  grid : k.grid = (c.blocks, c.heads, c.batches)
  block : k.block = (512, 1, 1)
  cluster : k.cluster = (1, 1, 1)
  /-- The shared memory that the kernel lays out itself, 227 KiB. -/
  dyn : k.dyn = 232448
  /-- No size is zero: the host launches nothing for an empty tensor. Of the columns the host compiles this text for 128, and for 120, the last eight of 128 then lying outside of the tensors. -/
  sizes : 0 < c.batches ∧ 0 < c.heads ∧ 0 < c.queries ∧ 0 < c.keys ∧ (c.dim = 120 ∨ c.dim = 128) ∧ (c.dimV = 120 ∨ c.dimV = 128)
  /-- The host and the kernel count rows, tiles, and the tiles of a group in signed 32-bit words, and the kernel adds a tile's rows to the keys. -/
  words : c.queries + 256 ≤ 2 ^ 31 ∧ c.keys + 256 ≤ 2 ^ 31 ∧ c.blocks * c.pairs < 2 ^ 31 ∧ c.group * c.blocks < 2 ^ 31
  /-- The rows of Q and of K. -/
  lengths : (k.arg 0).field 0 4 = c.queries ∧ (k.arg 1).field 0 4 = c.keys
  /-- The log-sum-exp: its address, and the numbers from a head to the next and from a sequence to the next. -/
  lse : (k.arg 4).field 0 8 = c.lse ∧ (k.arg 4).field 24 8 = c.queries ∧ (k.arg 4).field 32 8 = c.queries * c.heads
  /-- The scheduler's numbers: tiles of a head, heads, the heads of a group, and how many groups are full; and the dividers for the heads, the heads of a group, its tiles, and the heads left over for a last group. -/
  schedule : k.arg 14 = c.blocks ∧ k.arg 15 = c.heads ∧ k.arg 17 = c.group ∧ k.arg 26 = c.pairs / c.group
  dividers : 0 < c.group ∧ Divides (k.arg 18) c.heads ∧ Divides (k.arg 20) c.group ∧ Divides (k.arg 22) (c.group * c.blocks) ∧ Divides (k.arg 24) (max (c.pairs % c.group) 1)
  /-- The four maps, and no other. -/
  maps : k.maps = c.placed
  /-- Every row of the inputs is in memory and written. The inputs may share memory, as when all three are parts of one tensor. -/
  inputs : ∀ x, ∀ r < c.rows x, ∀ h < c.heads, ∀ b < c.batches, k.Written (c.rowAt x r h b) (2 * c.cols x)
  /-- The output and the log-sum-exp are in memory, freshly allocated: they share no byte with each other nor with a row of an input. -/
  outputs : k.Buffer c.out c.outSize ∧ k.Buffer c.lse c.lseSize ∧ 4 ∣ c.lse ∧ Apart c.out c.outSize c.lse c.lseSize ∧
    ∀ x, ∀ r < c.rows x, ∀ h < c.heads, ∀ b < c.batches, Apart (c.rowAt x r h b) (2 * c.cols x) c.out c.outSize ∧ Apart (c.rowAt x r h b) (2 * c.cols x) c.lse c.lseSize

/-! ## One call -/

/-- **An attention layer of Llama-2-7B in training**: four sequences of 4,096 tokens, 32 heads of 128 columns, Q, K and V each a tensor of its own, packed. The keys and values of a head are 2 MiB; the scheduler takes 16 heads together, the greatest power of two that keeps within 50 MiB. The addresses are ones that a driver gives. -/
def sampleCall : Call :=
  { batches := 4, heads := 32, queries := 4096, keys := 4096, dim := 128, dimV := 128
    start := fun | .q => 0x7fe93d200000 | .k => 0x7fe946000000 | .v => 0x7fe94f000000
    row := fun _ => 8192, head := fun _ => 256, batch := fun _ => 2 ^ 25
    out := 0x7fe958000000, lse := 0x7fe961000000, group := 16 }

/-- The host's divider for a power of two: the multiplier 1, and shifts that add up to the exponent. -/
def power (e : Nat) : Nat := 2 ^ e + 2 ^ 32 + 2 ^ 64 * min e 1 + 2 ^ 72 * (e - 1)

/-- **That launch.** The numbers are all zeros, the outputs unwritten. The scale is `log₂ e / √128`. The shapes, and the numbers that the kernel does not read, are the host's, but for parameters 10 and 11; the bits that stand for a map are its number in the list. -/
def sample : KLaunch :=
  let c := sampleCall
  let four (x y z w : Nat) : Nat := x + 2 ^ 32 * y + 2 ^ 64 * z + 2 ^ 96 * w
  { arch := Env.b300, grid := (16, 32, 4), block := (512, 1, 1), cluster := (1, 1, 1), dyn := 232448
    args := [four 4096 128 32 4, four 4096 128 32 4, four 128 4096 32 4, four 4096 128 32 4,
      c.lse + 2 ^ 64 * four 4096 32 4 0 + 2 ^ 192 * 4096 + 2 ^ 256 * (4096 * 32), 0, 1, 2, 3, 0x3e0293ee, 0, 0,
      2048, 1, 16, 32, 4, 16, power 5, 32, power 4, 16, power 8, 256, power 0, 1, 8, power 0, 1, 1]
    allocs := [⟨c.start .q, 2 ^ 27, fun _ => some 0⟩, ⟨c.start .k, 2 ^ 27, fun _ => some 0⟩, ⟨c.start .v, 2 ^ 27, fun _ => some 0⟩,
      ⟨c.out, 2 ^ 27, fun _ => none⟩, ⟨c.lse, 2 ^ 21, fun _ => none⟩]
    maps := c.placed
    mapOf := fun i => c.maps[i]?, leader := fun _ _ _ => 0, policy := fun _ => false }

theorem power_divides (e : Nat) (h : e ≤ 8) : Divides (power e) (2 ^ e) := by
  have cases_ : ∀ e ≤ 8, (power e).field 0 4 = 2 ^ e ∧ (power e).field 4 4 = 1 ∧ (power e).field 8 1 = min e 1 ∧ (power e).field 9 1 = e - 1 := by decide +kernel
  obtain ⟨h0, h1, h2, h3⟩ := cases_ e h
  refine ⟨h0, fun n hn => ?_⟩
  simp only [h1, h2, h3, Nat.mul_one, Nat.div_eq_of_lt (hn.trans (by decide : 2 ^ 31 < 2 ^ 32)), Nat.zero_add, Nat.sub_zero]
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  congr 2; omega

theorem sample_contract : Contract sample sampleCall where
  arch := rfl
  grid := rfl
  block := rfl
  cluster := rfl
  dyn := rfl
  sizes := by decide
  words := by decide
  lengths := by decide +kernel
  lse := by decide +kernel
  schedule := by decide +kernel
  dividers := ⟨by decide, power_divides 5 (by decide), power_divides 4 (by decide), power_divides 8 (by decide), power_divides 0 (by decide)⟩
  maps := rfl
  inputs x r hr h hh b hb := by
    have hr : r < 4096 := by cases x <;> exact hr
    have hh : h < 32 := hh
    have hb : b < 4 := hb
    cases x
    · exact ⟨_, .head _, by simp only [Call.rowAt, sampleCall]; omega, by simp only [Call.rowAt, Call.cols, sampleCall]; omega, fun _ _ => rfl⟩
    · exact ⟨_, .tail _ (.head _), by simp only [Call.rowAt, sampleCall]; omega, by simp only [Call.rowAt, Call.cols, sampleCall]; omega, fun _ _ => rfl⟩
    · exact ⟨_, .tail _ (.tail _ (.head _)), by simp only [Call.rowAt, sampleCall]; omega, by simp only [Call.rowAt, Call.cols, sampleCall]; omega, fun _ _ => rfl⟩
  outputs := by
    refine ⟨⟨_, .tail _ (.tail _ (.tail _ (.head _))), le_rfl, by decide +kernel⟩, ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), le_rfl, by decide +kernel⟩, by decide, by unfold Apart; decide +kernel, fun x r hr h hh b hb => ?_⟩
    have hr : r < 4096 := by cases x <;> exact hr
    have hh : h < 32 := hh
    have hb : b < 4 := hb
    cases x <;> simp only [Apart, Call.rowAt, Call.cols, Call.outSize, Call.lseSize, sampleCall] <;> omega

theorem sample_admits : ∃ d, decodeKernelText text = .ok d ∧ sample.Admits d :=
  ⟨_, text.decoded, KLaunch.admits_of_check (by decide +kernel)⟩

end Lachesis.FA4Causal
