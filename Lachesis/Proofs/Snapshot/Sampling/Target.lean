import Front.Prog

/-! # FlashInfer's top-k top-p sampling (`kernels/fi-topk-topp-sampling.ptx`)

FlashInfer's top-k and top-p sampling: for each output it draws one token at random from a row of probabilities, aiming
at the tokens that top-k and top-p keep, without sorting the row. SGLang samples a batch with it when some request cuts by
top-k or top-p, none by min-p, and none is seeded (sgl:layers/sampler.py:216, :386–392, :426–432).

`Contract` states what the host establishes about the launch, each clause citing its lines. The host is FlashInfer's
`top_k_top_p_sampling_from_probs`: every call that reaches this kernel, SGLang's among them. `fi:` is FlashInfer at
a3387d7baa (0.7.8), the source the kernel was compiled from, whose `sampling.cuh` is also v0.7.6.post1's; `cuh:` is its
`include/flashinfer/sampling.cuh`; `sgl:` is SGLang's `python/sglang/srt/` at 6d3b39e41e. `sizeof` was read from the
compiler; nothing was run.

**When the host launches this text.** For top-k and top-p applied together: `filter_apply_order="joint"`
(fi:flashinfer/sampling.py:2540–2554, :2776–2790) and the logits pipeline's fused step
(fi:flashinfer/logits_processor/operators.py:612–621); 32-bit token ids, so `indices` absent or `int32` (:616,
fi:csrc/sampling.cu:327); a vocabulary that is a multiple of 4 (cuh:2074, :2086); and `deterministic`, the default
(cuh:2086). On a B300 nothing else is chosen: the cluster kernel for short batches is for compute capability 9 alone
(cuh:1666), and FlashInfer compiles its own source for `sm_103a` (fi:flashinfer/compilation_context.py:294, :313, :365);
this kernel is that build but for its edits, its rounding marks (`text`) and the target named in it and in the entry's name.

**Left free:** the batch and the vocabulary, any size, an empty vocabulary included; the rows, which may be fewer or more
than the outputs when `indices` names them; which of `top_k`, `top_p`, `indices`, `seed` and `offset` come as tensors;
every value of every input, with no premise that a row sums to 1, that it holds no NaN, or that a threshold is in range;
the outputs' initial contents; the addresses, aligned as stated; which inputs overlap; the device and its SM count; the
grid's `%gridid`.

**Clauses marked ★ are guaranteed by no line of FlashInfer**, but asked of its caller. SGLang passes no `indices`,
contiguous thresholds, and as `probs` whole rows of its logits.

`Goal` is the kernel's claim (`KernelClaim text Contract`, `Front/Prog.lean`) and, beside it, `Output` of every complete
execution: which token is written for each output, how it is chosen, and which reads it is chosen from. -/

namespace Targets.FiTopkToppSampling
open Lachesis Lachesis.Front

/-- The kernel's text as compiled, read from the checkout this file is elaborated in (from its `Lachesis/` folder).

The text carries three edits (`index.json`): the weights and the counts above the two pivots are reduced as pairs, where
a struct's packs read a register no line wrote; a row's place in `probs` is computed in 64 bits; and CUB's warp sum marks
its rounding (E-reduce-pairs, E-row64, E-cub-rn). It is built with `-fmad=false`, which FlashInfer does not pass: the flag
marks the rounding of every other float operation, and splits the one step nvcc would fuse (`Target`). -/
def text : String := by_elab
  return Lean.mkStrLit (← IO.FS.readFile "../kernels/fi-topk-topp-sampling.ptx")

-- `index.json`'s text, sha256 `766ff87c…`; a changed text fails here.
#guard text.length == 65349 && text.hash == 8486498658509319288

/-! ## Reading a launch -/

/-- Argument `i`: an address, or a 32- or 64-bit number (cuh:1228–1230, :2081–2083). -/
def arg (ℓ : KLaunch) (i : Nat) : Nat := ℓ.args.getD i 0

/-- The outputs, one per CTA, and the vocabulary. -/
def B (ℓ : KLaunch) : Nat := ℓ.grid.1
def V (ℓ : KLaunch) : Nat := arg ℓ 8

/-- The tensors' addresses, 0 for one that is not passed: the probabilities, a row of `V` floats after another; a
threshold for each row (`topKs`, `topPs`); the sampled ids and whether each is valid; the row of each output; and the
random generator's seeds and offsets. -/
def probs (ℓ : KLaunch) : Nat := arg ℓ 0
def topKs (ℓ : KLaunch) : Nat := arg ℓ 1
def topPs (ℓ : KLaunch) : Nat := arg ℓ 2
def tokens (ℓ : KLaunch) : Nat := arg ℓ 3
def valid (ℓ : KLaunch) : Nat := arg ℓ 4
def indices (ℓ : KLaunch) : Nat := arg ℓ 5
def seeds (ℓ : KLaunch) : Nat := arg ℓ 9
def offsets (ℓ : KLaunch) : Nat := arg ℓ 11

/-- What byte `a` of global memory holds at the launch (`KLaunch.init`): leftover contents where nothing was written or
allocated. -/
def byte (ℓ : KLaunch) (d : KDecoded) (a : Nat) : Val := ((ℓ.allocLoc 1 a).map (ℓ.init d)).getD .leftover

/-- The number in the `n` bytes from `a` at the launch, least significant first. -/
def number (ℓ : KLaunch) (d : KDecoded) (a n : Nat) : Nat :=
  ((List.range n).map fun i => (((byte ℓ d (a + i)).part 8 0).getD 0) * 256 ^ i).sum

/-- The row of `probs` that output `b` is drawn from. -/
def row (ℓ : KLaunch) (d : KDecoded) (b : Nat) : Nat := if indices ℓ = 0 then b else number ℓ d (indices ℓ + 4 * b) 4

/-- The tensors the kernel reads, when `probs` has `rows` rows: each one's address, alignment and bytes. A tensor of one
seed (offset) serves every output, its stride 0 (argument 13, 14); else there is one per output, its stride 1. -/
def inputs (ℓ : KLaunch) (rows : Nat) : List (Nat × Nat × Nat) :=
  (probs ℓ, 16, 4 * rows * V ℓ) ::
    [(topKs ℓ, 4, 4 * rows), (topPs ℓ, 4, 4 * rows), (indices ℓ, 4, 4 * B ℓ),
      (seeds ℓ, 8, 8 * if arg ℓ 13 = 1 then B ℓ else 1),
      (offsets ℓ, 8, 8 * if arg ℓ 14 = 1 then B ℓ else 1)].filter (·.1 ≠ 0)

/-- The tensors the kernel writes: address and bytes. -/
def outputs (ℓ : KLaunch) : List (Nat × Nat) := [(tokens ℓ, 4 * B ℓ), (valid ℓ, B ℓ)]

/-- The `n` bytes from `a` and the `m` from `c` are apart. -/
abbrev Apart (a n c m : Nat) : Prop := a + n ≤ c ∨ c + m ≤ a

/-! ## The contract -/

/-- **What FlashInfer's host establishes about a launch**, `probs` having `rows` rows. -/
def Contract (ℓ : KLaunch) (d : KDecoded) : Prop := ∃ rows,
  -- The front end's launch (`KLaunch.Admits`): PTX's ranges, one argument within each parameter, disjoint allocations.
  -- CUDA refuses a launch outside PTX's ranges, so none runs.
  ℓ.Admits d ∧
  -- One CTA per output, in one dimension (cuh:2079). CUDA launches no empty grid.
  (0 < B ℓ ∧ ℓ.grid.2 = (1, 1)) ∧
  -- 1024 threads, for compute capability 8 and later (cuh:80–83, :2077, :2080).
  ℓ.block = (1024, 1, 1) ∧
  -- `cudaLaunchKernel` with no cluster dimension (cuh:2092).
  ℓ.cluster = (1, 1, 1) ∧
  -- `sizeof(SamplingTempStorage<1024, …>)` bytes of dynamic shared memory (cuh:2078, :2092).
  ℓ.dyn = 2080 ∧
  -- The kernel compiled to read 4 floats at a time is the one for `gcd(4, V) = 4` (cuh:2074, :2086).
  V ℓ % 4 = 0 ∧
  -- The strides of the seeds and the offsets (fi:csrc/sampling.cu:57–59).
  (arg ℓ 13 ≤ 1 ∧ arg ℓ 14 ≤ 1) ∧
  -- Each output's row is one of `probs`. With no `indices` there is an output for each row (fi:flashinfer/sampling.py:
  -- 615, :621). ★ With `indices`, that each "maps … to a row in probs" (:2612–2613) is the caller's duty: no line checks
  -- the values.
  (∀ b < B ℓ, row ℓ d b < rows) ∧
  -- Each input is allocated, aligned and holds values: `probs`, `rows × V` and contiguous (fi:csrc/sampling.cu:304,
  -- :307); a threshold for each row (:319–320, fi:csrc/sampling_utils.h:34–38); a row for each output (fi:flashinfer/
  -- sampling.py:615); one seed and one offset, or one for each output (fi:csrc/sampling.cu:35–56). PyTorch places an
  -- element at a multiple of its size. ★ That each was ever written is the caller's duty. ★ `probs` at a multiple of
  -- 16: the kernel loads 4 floats at once, and no line checks a view that starts elsewhere. ★ `top_k`, `top_p` and
  -- `indices` contiguous and on the GPU: only their lengths and types are checked, so a threshold expanded from one
  -- element is read past its end.
  (∀ x ∈ inputs ℓ rows, x.1 % x.2.1 = 0 ∧ ∀ j < x.2.2, byte ℓ d (x.1 + j) ≠ .leftover) ∧
  -- The outputs are allocated afresh for the call (fi:flashinfer/sampling.py:621–622), so apart from each other and from
  -- every input. Their contents are left free.
  (tokens ℓ % 4 = 0 ∧ (∀ o ∈ outputs ℓ, ∀ j < o.2, (ℓ.allocLoc 1 (o.1 + j)).isSome) ∧
    Apart (tokens ℓ) (4 * B ℓ) (valid ℓ) (B ℓ) ∧ ∀ o ∈ outputs ℓ, ∀ x ∈ inputs ℓ rows, Apart o.1 o.2 x.1 x.2.2)

/-! ## What the kernel computes: one token drawn from each row, by rejection

A token is *kept* if fewer than `k` tokens of its row are more probable and those weigh less than `p` in total: top-k and
top-p together, ties kept. Rather than find the kept tokens, the kernel draws and checks. It holds an interval
`low … high`, first `0 … 1`: tokens at or below `low` are out. In each round it

1. draws a token at random among the *candidates*, those more probable than `low`, in proportion to their probabilities:
   the first at which their running sum passes a random fraction of their weight (`Scanned`);
2. weighs and counts the tokens more probable than the drawn one, and writes the drawn one if it is kept;
3. else moves `low` up, and perhaps `high` down, by whether the midpoint of the drawn one's probability and `high` would
   be kept (`narrowed`), and draws again from what is left.

Two things follow on a row that is no distribution, which nothing excludes. The first round takes the row to weigh 1: if
it weighs less, the last candidate also gets the draws that nothing covers; if more, tokens past a running sum of 1 are
not drawn in it. And when the interval closes (`high ≤ low`, as where a probability exceeds 1), the drawn token is
written, as valid, though it was not kept.

`Sampled` states this over the row's numbers, with every floating-point step named: a sum (`FloatSum`), a comparison
(`Less`), the random target (`Target`) and the midpoint (`Midpoint`). It says that a sum adds each of its numbers once,
not in which order, and nothing of rounding error, so not how near the draw comes to the exact distribution. The random
numbers are given exactly (`random`). -/

/-- `v` is what `.f32` operation `o`, rounded to nearest, can give on `xs`, subnormals flushed or not. A relation, since
PTX leaves a NaN's bits open. -/
def Rounded (o : Float.Arith) (xs : List Nat) (v : Nat) : Prop :=
  ∃ ftz, (AluOp.flt o Float.f32 1 .rn ftz false).gives xs v

/-- `x < y` of two floats, as the kernel's `setp` decides it: false of a NaN, a subnormal taken as 0. -/
def Less (x y : Nat) : Bool :=
  (⟨true, false, false, false⟩ : Float.Rel).holds ((Float.f32.ex true x).cmp (Float.f32.ex true y))

/-- **`v` is a floating-point sum of the numbers `xs`**: each added once, two partial sums at a time, in some order. -/
inductive FloatSum : List Nat → Nat → Prop
  | none : FloatSum [] 0
  | one (x : Nat) : FloatSum [x] x
  | add {xs ys zs : List Nat} {a b v : Nat} :
      FloatSum xs a → FloatSum ys b → Rounded .add [a, b] v → zs.Perm (xs ++ ys) → FloatSum zs v

/-- One round of the Philox4x32 generator on four 32-bit words, with the key's two. -/
def philoxRound : Nat × Nat → Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat := fun (k, l) (x, y, z, w) =>
  let (a, c) := (0xD2511F53 * x, 0xCD9E8D57 * z)
  ((c / 2 ^ 32) ^^^ y ^^^ k, c % 2 ^ 32, (a / 2 ^ 32) ^^^ w ^^^ l, a % 2 ^ 32)

/-- Philox4x32-10, ten rounds: the four random words for a 64-bit seed and a 128-bit counter. -/
def philox (seed counter : Nat) : List Nat :=
  let word := fun n i => bits n (32 * i) 32
  let (x, y, z, w) := (List.range 10).foldl (fun s i => philoxRound
      ((word seed 0 + i * 0x9E3779B9) % 2 ^ 32, (word seed 1 + i * 0xBB67AE85) % 2 ^ 32) s)
    (word counter 0, word counter 1, word counter 2, word counter 3)
  [x, y, z, w]

/-- **Random number `t` of output `b`**, 32 bits: number `offset + t` of the stream that cuRAND's generator gives for
`seed` and subsequence `b` (cuh:1238–1239). -/
def random (seed offset b t : Nat) : Nat :=
  (philox seed (2 ^ 64 * b + (offset + t) / 4)).getD ((offset + t) % 4) 0

/-- `u = q · r`, for `r` the random number `n` taken to a float in `(0, 1]`, `n / 2^32 + 1 / 2^33` in one rounding: the kernel
multiplies and then adds, and its product, by a power of two, is exact. -/
def Target (n q u : Nat) : Prop := ∃ x r,
  (AluOp.fcvt (.int 32 false) Float.f32 1 1 .rn false false false).gives [n] x ∧
    Rounded .fma [x, 0x2F800000, 0x2F000000] r ∧ Rounded .mul [q, r] u

/-- `m = (x + y) / 2`. -/
def Midpoint (x y m : Nat) : Prop := ∃ s, Rounded .add [x, y] s ∧ Rounded .mul [s, 0x3F000000] m

section
variable (P : Nat → Nat) (n k p : Nat)

/-- The tokens before `e` more probable than `x`, in order, `P j` being token `j`'s probability, a float. -/
def above (x e : Nat) : List Nat := (List.range e).filter fun j => Less x (P j)

/-- **The token drawn for target `u` among the candidates of `low`**, in a row of `n`. The scan reads 4096 tokens at a
time and stops after the first chunk `c` at which the candidates so far weigh more than `u`, or after the last. It
takes the first candidate of that chunk with whose weight the running sum passes `u`; where rounding leaves none, the
last candidate it has read; and none if it has read none. -/
def Scanned (low u : Nat) (s : Option Nat) : Prop := ∃ (total upTo : Nat → Nat) (c : Nat),
  let read := fun i => above P low (min n (4096 * (i + 1)))
  (∀ i, FloatSum ((read i).map P) (total i)) ∧ (∀ j, FloatSum ((above P low (j + 1)).map P) (upTo j)) ∧
  (c = 0 ∨ 4096 * c < n) ∧ (∀ i < c, ¬Less u (total i)) ∧ (Less u (total c) ∨ n ≤ 4096 * (c + 1)) ∧
  s = ((read c).find? fun j => Less u (total c) && decide (4096 * c ≤ j) && Less u (upTo j)).or (read c).getLast?

/-- The tokens more probable than `x` weigh `m`. -/
def Weight (x m : Nat) : Prop := FloatSum ((above P x n).map P) m

/-- **Probability `x` is kept**, `m` being the weight of the tokens more probable: they are fewer than `k` and weigh less
than `p`. -/
def Kept (x m : Nat) : Prop := (above P x n).length < k ∧ Less m p

open Classical in
/-- The next round's `low` and `high`, and the weight of its candidates, after a token of probability `x` was rejected:
`m` is the weight above `x`, `mid` the midpoint of `x` and `high`, `m'` the weight above it. If the midpoint is kept the
threshold lies between `x` and it; if not, above it. -/
noncomputable def narrowed (x high m mid m' : Nat) : Nat × Nat × Nat :=
  if Kept P n k p mid m' then (x, mid, m) else (mid, high, m')

/-- **From round `t` on, with interval `low … high` and candidates weighing `q`, the token written is `s`**, or none if
no candidate is left. `rand t` is the round's random number. -/
inductive Sampled (rand : Nat → Nat) : Nat → Nat × Nat × Nat → Option Nat → Prop
  /-- No candidate is left. -/
  | nothing {t low high q u} : Target (rand t) q u → Scanned P n low u none → Sampled rand t (low, high, q) none
  /-- The drawn token is kept. -/
  | kept {t low high q u s m} : Target (rand t) q u → Scanned P n low u (some s) →
      Weight P n (P s) m → Kept P n k p (P s) m → Sampled rand t (low, high, q) (some s)
  /-- It is not, and the interval narrows to nothing: the drawn token is written all the same. -/
  | last {t low high q u s m mid m'} : Target (rand t) q u → Scanned P n low u (some s) →
      Weight P n (P s) m → ¬Kept P n k p (P s) m → Midpoint (P s) high mid → Weight P n mid m' →
      ¬Less (narrowed P n k p (P s) high m mid m').1 (narrowed P n k p (P s) high m mid m').2.1 →
      Sampled rand t (low, high, q) (some s)
  /-- It is not, and the next round draws from the narrower interval. -/
  | again {t low high q u s m mid m' r} : Target (rand t) q u → Scanned P n low u (some s) →
      Weight P n (P s) m → ¬Kept P n k p (P s) m → Midpoint (P s) high mid → Weight P n mid m' →
      Less (narrowed P n k p (P s) high m mid m').1 (narrowed P n k p (P s) high m mid m').2.1 →
      Sampled rand (t + 1) (narrowed P n k p (P s) high m mid m') r → Sampled rand t (low, high, q) r

end

variable (ℓ : KLaunch) (d : KDecoded)

/-- What output `b` is decided from, the launch's numbers: the probability of token `j` in its row, its row's `k` and
`p`, and its seed and offset, each from its tensor or, where none is passed, from the argument. -/
def prob (b j : Nat) : Nat := number ℓ d (probs ℓ + 4 * (V ℓ * row ℓ d b + j)) 4
def topK (b : Nat) : Nat := if topKs ℓ = 0 then arg ℓ 6 else number ℓ d (topKs ℓ + 4 * row ℓ d b) 4
def topP (b : Nat) : Nat := if topPs ℓ = 0 then arg ℓ 7 else number ℓ d (topPs ℓ + 4 * row ℓ d b) 4
def seed (b : Nat) : Nat := if seeds ℓ = 0 then arg ℓ 10 else number ℓ d (seeds ℓ + 8 * (arg ℓ 13 * b)) 8
def offset (b : Nat) : Nat := if offsets ℓ = 0 then arg ℓ 12 else number ℓ d (offsets ℓ + 8 * (arg ℓ 14 * b)) 8

/-- Where those numbers lie, and the row's own index, in the tensors passed: addresses and bytes. -/
def sources (b : Nat) : List (Nat × Nat) :=
  (probs ℓ + 4 * (V ℓ * row ℓ d b), 4 * V ℓ) ::
    ([(topKs ℓ, 4 * row ℓ d b, 4), (topPs ℓ, 4 * row ℓ d b, 4), (indices ℓ, 4 * b, 4),
      (seeds ℓ, 8 * (arg ℓ 13 * b), 8), (offsets ℓ, 8 * (arg ℓ 14 * b), 8)].filter (·.1 ≠ 0)).map
        fun (a, i, n) => (a + i, n)

variable {E : Type} (X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)

/-- Location `l` is one of the bytes of `xs`, tensors given by their addresses and bytes. -/
def Among (xs : List (Nat × Nat)) (l : Loc) : Prop := ∃ x ∈ xs, ∃ j < x.2, ℓ.allocLoc 1 (x.1 + j) = some l

/-- The `n` bytes from `a` end as number `v`, written by one store of CTA `b`, which no write follows. -/
def Written (b a n v : Nat) : Prop := ∃ s, X.IsThread s ∧ X.Writes s ∧ X.ctaOf s = b ∧ X.wv s = .num v ∧
  ∀ j < n, ∃ l, ℓ.allocLoc 1 (a + j) = some l ∧ (X.fp s)[j]? = some l ∧ ∀ w, X.In w l → ¬X.co s w

/-- **What an execution computes.** Every byte of global memory that CTA `b` reads is the launch's own, and one of those
output `b` is decided from. CTA `b` writes the token sampled from them, starting from the interval `0 … 1` and
candidates weighing 1, and that it is valid; or, where no candidate is left, token 0 and that it is not. And the kernel
writes no other byte of global memory.

The token is stated for a vocabulary below `2^31`, a bound the host does not check. Past it, a 32-bit signed id names not
every token, and the kernel, which keeps the vocabulary's size as such an id for "none yet" (lines 233, 629–641), records
no draw below `2^31`, so it samples wrongly. The rest of the claim holds there too. -/
def Output : Prop :=
  (∀ r l, X.Reads r → X.In r l → X.space l = .global →
    Among ℓ (sources ℓ d (X.ctaOf r)) l ∧ ∃ w, X.IsInit w ∧ X.rf w l r) ∧
  (V ℓ < 2 ^ 31 → ∀ b < B ℓ, ∃ s,
    Sampled (prob ℓ d b) (V ℓ) (topK ℓ d b) (topP ℓ d b) (random (seed ℓ d b) (offset ℓ d b) b)
      0 (0, 0x3F800000, 0x3F800000) s ∧
    Written ℓ X b (tokens ℓ + 4 * b) 4 (s.getD 0) ∧ Written ℓ X b (valid ℓ + b) 1 (if s.isSome then 1 else 0)) ∧
  ∀ w l, X.Writes w → ¬X.IsInit w → X.In w l → X.space l = .global → Among ℓ (outputs ℓ) l

/-- The kernel's claim, and what every complete execution of every launch the contract admits computes. -/
def Goal : Prop :=
  KernelClaim text Contract ∧
  ∀ ℓ d, decodeKernelText text = .ok d → Contract ℓ d →
    ∀ runs, (ℓ.prog d).Runs runs → (ℓ.prog d).Complete runs →
      ∀ (E : Type) (X : Exec _ E), (ℓ.prog d).Executes runs X → X.Admitted → Output ℓ d X

/-! ## Three launches the contract admits

* SGLang's for 256 requests of DeepSeek-V3 (129280 tokens), a top-k and a top-p for each: 256 CTAs.
* Four samples of one row of Qwen3's 151936 tokens, through `indices`, with one top-k and one top-p, and a seed and an
  offset for each: 4 CTAs.
* 40000 requests of Qwen3, a top-k and a top-p for each: 6.1 billion probabilities, 24 GB, past `2^32` entries. -/

/-- The tensors: `probs`, `top_k`, `top_p`, `indices`, `seed` and `offset`, and, their bytes leftover, the sampled ids
and `valid`; tensor `i` at `i · 2^36`. -/
def buffers (b rows n : Nat) : List Alloc :=
  [⟨1 * 2 ^ 36, 4 * rows * n, fun _ => some 0⟩, ⟨2 * 2 ^ 36, 4 * rows, fun _ => some 0⟩,
    ⟨3 * 2 ^ 36, 4 * rows, fun _ => some 0⟩, ⟨4 * 2 ^ 36, 4 * b, fun _ => some 0⟩, ⟨5 * 2 ^ 36, 8 * b, fun _ => some 0⟩,
    ⟨6 * 2 ^ 36, 8 * b, fun _ => some 0⟩, ⟨7 * 2 ^ 36, 4 * b, fun _ => none⟩, ⟨8 * 2 ^ 36, b, fun _ => none⟩]

/-- **FlashInfer's launch** for `b` outputs over `rows` rows of `n` tokens: with a top-k and a top-p for each row and one
seed and offset; or, `shared`, with `indices`, a top-k of 50 and a top-p of 0.9 for all, and a seed and an offset for each
output. -/
def launch (b rows n : Nat) (shared : Bool) : KLaunch :=
  { grid := (b, 1, 1), block := (1024, 1, 1), dyn := 2080, allocs := buffers b rows n,
    args := if shared then
        [1 * 2 ^ 36, 0, 0, 7 * 2 ^ 36, 8 * 2 ^ 36, 4 * 2 ^ 36, 50, 0x3F666666, n, 5 * 2 ^ 36, 0, 6 * 2 ^ 36, 0, 1, 1]
      else [1 * 2 ^ 36, 2 * 2 ^ 36, 3 * 2 ^ 36, 7 * 2 ^ 36, 8 * 2 ^ 36, 0, 0, 0, n, 0, 42, 0, 1024, 0, 0] }

/-- `findSome?` of a list one element of which alone gives a value. -/
theorem launch_findSome {α β : Type} {f : α → Option β} {a : α} {x : β} (hfa : f a = some x) :
    ∀ {l : List α}, a ∈ l → (∀ k ∈ l, k ≠ a → f k = none) → l.findSome? f = some x
  | [], h, _ => by simp at h
  | k :: l, h, ho => by
    by_cases hk : k = a
    · subst hk; simp [List.findSome?, hfa]
    · simp only [List.findSome?, ho k List.mem_cons_self hk]
      exact launch_findSome hfa ((List.mem_cons.1 h).resolve_left (Ne.symm hk))
        fun k' hk' hne => ho k' (List.mem_cons_of_mem _ hk') hne

/-- Allocations pairwise disjoint as a list are disjoint by index (`KLaunch.Admits`). -/
theorem launch_disjoint {ℓ : KLaunch}
    (hpw : ℓ.allocs.Pairwise fun A A' => A.base + A.size ≤ A'.base ∨ A'.base + A'.size ≤ A.base) (k k' : Nat)
    (A A' : Alloc) (hk : ℓ.allocs[k]? = some A) (hk' : ℓ.allocs[k']? = some A') (hne : k ≠ k') :
    A.base + A.size ≤ A'.base ∨ A'.base + A'.size ≤ A.base := by
  obtain ⟨hk1, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  obtain ⟨hk2, rfl⟩ := List.getElem?_eq_some_iff.1 hk'
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact List.pairwise_iff_getElem.1 hpw k k' hk1 hk2 h
  · exact (List.pairwise_iff_getElem.1 hpw k' k hk2 hk1 h).symm

/-- A byte of an allocation among disjoint ones is named at its offset in it. -/
theorem launch_allocLoc {ℓ : KLaunch}
    (hpw : ℓ.allocs.Pairwise fun A A' => A.base + A.size ≤ A'.base ∨ A'.base + A'.size ≤ A.base) {A : Alloc}
    (hA : A ∈ ℓ.allocs) : ∃ i, ℓ.allocs[i]? = some A ∧
      ∀ j < A.size, ℓ.allocLoc 1 (A.base + j) = some (.heap i (A.base + j - A.base)) := by
  obtain ⟨i, hA⟩ := List.mem_iff_getElem?.1 hA
  refine ⟨i, hA, fun j hj => ?_⟩
  unfold KLaunch.allocLoc
  simp only [Nat.mod_one, ↓reduceIte]
  refine launch_findSome (a := (A, i))
    (by simp only [ite_eq_left_iff]; exact fun h => absurd ⟨by omega, by omega⟩ h)
    (List.mk_mem_zipIdx_iff_getElem?.2 hA) ?_
  rintro ⟨A', k⟩ hk hne
  have hk' := List.mk_mem_zipIdx_iff_getElem?.1 hk
  have hd := launch_disjoint hpw k i A' A hk' hA fun e => by subst e; rw [hA] at hk'; cases hk'; exact hne rfl
  simp only [ite_eq_right_iff]
  exact fun h => absurd h (by omega)

/-- A byte of an allocation of zeros among disjoint ones holds 0. -/
theorem launch_byte {ℓ : KLaunch} {d : KDecoded}
    (hpw : ℓ.allocs.Pairwise fun A A' => A.base + A.size ≤ A'.base ∨ A'.base + A'.size ≤ A.base) {A : Alloc}
    (hA : A ∈ ℓ.allocs) (hi : A.init = fun _ => some 0) : ∀ j < A.size, byte ℓ d (A.base + j) = .num 0 := by
  obtain ⟨i, hA, h⟩ := launch_allocLoc hpw hA
  intro j hj
  simp [byte, h j hj, KLaunch.init, Loc.init, hA, hi]

/-- **The contract admits the three launches** of a decode with the parameters' sizes `h` says, no `.global` variable, no
directive and no pairing, as the text's is. -/
theorem launches {d : KDecoded} (h : (d.params.map (·.size), (d.V.vars.filter (·.space == .global)).isEmpty, d.dirs, d.peers) =
      ([8, 8, 8, 8, 8, 8, 4, 4, 4, 8, 8, 8, 8, 4, 4], true, [], false)) :
    ∀ s ∈ [(256, 256, 129280, false), (4, 1, 151936, true), (40000, 40000, 151936, false)],
      Contract (launch s.1 s.2.1 s.2.2.1 s.2.2.2) d := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨hp, hg, hdirs, hpeers⟩ := h
  have hlen : d.params.length = 15 := by have := congrArg List.length hp; simpa using this
  have hargs : ∀ xs : List Nat, (∀ q ∈ (d.params.map (·.size)).zip xs, q.2 < 256 ^ q.1) →
      ∀ q x, (q, x) ∈ d.params.zip xs → x < 256 ^ q.size := fun xs hx q x h =>
    hx (q.size, x) (by rw [List.zip_map_left]; exact List.mem_map.2 ⟨(q, x), h, rfl⟩)
  -- an allocation below the shared window holds no declared variable's byte: the decode declares no `.global` one
  have hoff : ∀ ℓ : KLaunch, (∀ A ∈ ℓ.allocs, A.base + A.size ≤ sharedGeneric) → ∀ A ∈ ℓ.allocs, ∀ c t n,
      A.base ≤ n → n < A.base + A.size → (d.vars ℓ.dyn).locateIn ℓ.clusters c t .generic 1 n = none := by
    intro ℓ hlow A hA c t n _ h2
    have := hlow A hA
    have h1 : ¬sharedGeneric ≤ n := by omega
    have h2 : ¬localGeneric ≤ n := by have : sharedGeneric < localGeneric := by decide
                                      omega
    have hv : (d.vars ℓ.dyn).vars.filter (·.space == .global) = [] := by
      have h0 := List.filter_eq_nil_iff.1 (List.isEmpty_iff.1 hg)
      unfold KDecoded.vars
      rw [List.filter_map, List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro v hv'
      simp only [Function.comp_apply]
      split <;> exact h0 v hv'
    simp only [Vars.locateIn_generic, h1, h2, false_and, ↓reduceIte, Vars.locate, hv, List.findSome?_nil]
  -- the inputs lie in the first six tensors, all zeros, and the outputs in some
  have hin : ∀ (b rows n : Nat) (sh : Bool), (∀ x ∈ inputs (launch b rows n sh) rows, x.1 % x.2.1 = 0 ∧
      ∃ A ∈ (buffers b rows n).take 6, A.base = x.1 ∧ x.2.2 ≤ A.size) →
      ((buffers b rows n).Pairwise fun A A' => A.base + A.size ≤ A'.base ∨ A'.base + A'.size ≤ A.base) →
      ∀ x ∈ inputs (launch b rows n sh) rows, x.1 % x.2.1 = 0 ∧
        ∀ j < x.2.2, byte (launch b rows n sh) d (x.1 + j) ≠ .leftover := by
    intro b rows n sh h hpw x hx
    obtain ⟨ha, A, hA, hb, hs⟩ := h x hx
    refine ⟨ha, fun j hj => ?_⟩
    rw [← hb, launch_byte (ℓ := launch b rows n sh) hpw (List.mem_of_mem_take hA) ?_ j (by omega)]
    · simp
    · simp only [buffers, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hout : ∀ ℓ : KLaunch, (∀ o ∈ outputs ℓ, ∃ A ∈ ℓ.allocs, A.base = o.1 ∧ o.2 ≤ A.size) →
      (ℓ.allocs.Pairwise fun A A' => A.base + A.size ≤ A'.base ∨ A'.base + A'.size ≤ A.base) →
      ∀ o ∈ outputs ℓ, ∀ j < o.2, (ℓ.allocLoc 1 (o.1 + j)).isSome := by
    intro ℓ h hpw o ho j hj
    obtain ⟨A, hA, hb, hs⟩ := h o ho
    obtain ⟨i, -, h⟩ := launch_allocLoc hpw hA
    rw [← hb, h j (by omega)]; rfl
  -- four samples of row 0
  have hrow : ∀ b < 4, row (launch 4 1 151936 true) d b < 1 := by
    intro b hb
    have h0 := launch_byte (ℓ := launch 4 1 151936 true) (d := d) (A := ⟨4 * 2 ^ 36, 4 * 4, fun _ => some 0⟩) (by decide)
      (by simp [launch, buffers]) rfl
    have hz : ∀ i < 4, byte (launch 4 1 151936 true) d (4 * 2 ^ 36 + 4 * b + i) = .num 0 := fun i hi => by
      rw [Nat.add_assoc]; exact h0 _ (by change _ < 4 * 4; omega)
    have hx : indices (launch 4 1 151936 true) = 4 * 2 ^ 36 := by decide
    simp only [row, hx, number, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
      List.map_nil, hz 0 (by omega), hz 1 (by omega), hz 2 (by omega), hz 3 (by omega)]
    rw [ite_eq_right (by decide)]
    decide
  intro s hs
  refine ⟨s.2.1, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> dsimp only
  all_goals
    refine ⟨⟨by decide, by decide, by rw [hlen]; rfl, hargs _ (by rw [hp]; decide), by decide,
      launch_disjoint (by decide), hoff _ (by decide), by decide, by simp [launch], by rw [hdirs, hpeers]; decide⟩,
      by decide, rfl, rfl, rfl, by decide, by decide, ?_, hin _ _ _ _ (by decide) (by decide), by decide,
      hout _ (by decide) (by decide), by decide, by decide⟩
  · exact fun b hb => hb
  · exact hrow
  · exact fun b hb => hb

end Targets.FiTopkToppSampling
