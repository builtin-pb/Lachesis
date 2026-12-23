import Front.Prog

/-! # TransformerEngine's FP8 cast (`kernels/te-cast-fp8.ptx`, retargeted to `sm_103a`)

TransformerEngine's FP8 cast with one scale for the whole tensor: `output[i] = fp8(scale · input[i])` for the `N` bf16
numbers of `input`, in FP8 e4m3. With it the kernel raises `amax` to the largest `|input[i]|`, NaNs passed over, from
which the framework sets the next step's scale, and stores `1 / scale` for whoever reads the FP8 tensor.

The host is `quantize_1D` (te:common/cast/fp8/quantize_fp8.cuh:374–407), the kernel's one launch site, reached through
`nvte_quantize` and `nvte_multi_tensor_quantize` (te:common/cast/cast.cu:21–28, :37–58) for delayed or current scaling
when the FP8 tensor keeps no transposed copy (te:common/cast/dispatch/quantize.cuh:84–106). `Contract` states what it
and its callers in TransformerEngine establish about the launch, each clause citing its lines: `te:` is
TransformerEngine's `transformer_engine/` at 0e5243c54c. One clause, marked, fails on one of the host's paths; that the
floats are aligned and the buffers disjoint rests on PyTorch's and XLA's allocators, not on a check of
TransformerEngine's.

Left free: the number of blocks, the buffers' addresses (aligned as stated), every input number, the scale, `amax`'s old
value, the outputs' old contents, which of `amax`, `scale` and `noop` the host passes, whether two buffers that are only
read overlap, `%gridid`, and what no instruction here depends on: the device and the dynamic shared memory.

`Goal` is the kernel's claim (`KernelClaim text Contract`, `Front/Prog.lean`): the PTX decodes, `Contract` admits a
launch (`examples` names three), and every launch it admits is safe and realizable; and, beside it, `Output` of every
complete execution: which writes supply the outputs and every number they are made from. The file needs only the front
end. -/

namespace Lachesis.Cast
open Lachesis Lachesis.Front

/-- **The text a B300 runs**: the shipped file, compiled for `sm_100a`, with its `.target` line reading `sm_103a`.
It is built with `-fmad=false`, which TransformerEngine does not pass: the text then marks the rounding of its 128
multiplies, and ptxas 13.3 gives it the machine code of TransformerEngine's own build.
TransformerEngine compiles `cast.cu` for `sm_100a` and `sm_103a` apart, with no generic Blackwell code
(te:common/CMakeLists.txt:109–116, :354, :414–430), and an `a` target runs on its own architecture only (S:47985–47988).
The entry's recipe rerun with `-arch=sm_103a` gives exactly this text. It is read from the checkout this file is
elaborated in (from its `Lachesis/` folder). -/
def text : String := by_elab
  let shipped ← IO.FS.readFile "../kernels/te-cast-fp8.ptx"
  return Lean.mkStrLit (shipped.replace ".target sm_100a" ".target sm_103a")

-- The compiler's `sm_103a` text (58,878 bytes, sha256 `9ca140e6…`); a changed text fails here.
#guard text.length == 58878 && text.hash == 9965409782237577402

/-! ## Reading a launch -/

/-- The arguments, in the kernel's order (te:common/cast/fp8/quantize_fp8.cuh:402–404): six addresses and the number of
elements. The host may pass 0 for `amax`, `scale` and `noop`. -/
def input (ℓ : KLaunch) : Nat := ℓ.args.getD 0 0
def output (ℓ : KLaunch) : Nat := ℓ.args.getD 1 0
def amax (ℓ : KLaunch) : Nat := ℓ.args.getD 2 0
def scaleInv (ℓ : KLaunch) : Nat := ℓ.args.getD 3 0
def scale (ℓ : KLaunch) : Nat := ℓ.args.getD 4 0
def N (ℓ : KLaunch) : Nat := ℓ.args.getD 5 0
def noop (ℓ : KLaunch) : Nat := ℓ.args.getD 6 0

/-- The float at `a`, as a buffer (address and bytes); none where the host passes 0. -/
def float? (a : Nat) : List (Nat × Nat) := if a = 0 then [] else [(a, 4)]

/-- The buffers the kernel reads when it casts: `N` bf16 numbers and up to three floats, `amax` among them, which it
updates. -/
def read (ℓ : KLaunch) : List (Nat × Nat) :=
  (input ℓ, 2 * N ℓ) :: float? (scale ℓ) ++ float? (noop ℓ) ++ float? (amax ℓ)

/-- The buffers the kernel writes: `N` FP8 numbers and one or two floats. -/
def written (ℓ : KLaunch) : List (Nat × Nat) := (output ℓ, N ℓ) :: (scaleInv ℓ, 4) :: float? (amax ℓ)

/-- Two buffers share no byte. -/
abbrev Apart (p q : Nat × Nat) : Prop := p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1

/-- Every byte of a buffer is allocated and holds a value when the kernel starts, not leftover contents. -/
def Held (ℓ : KLaunch) (d : KDecoded) (p : Nat × Nat) : Prop :=
  ∀ j < p.2, (ℓ.allocLoc 1 (p.1 + j)).any (ℓ.init d · != .leftover)

/-- The bytes of `x`, a 32-bit number, lie at address `a` when the kernel starts. -/
def Holds (ℓ : KLaunch) (d : KDecoded) (a x : Nat) : Prop :=
  ∀ t < 4, (ℓ.allocLoc 1 (a + t)).map (ℓ.init d) = some (.num (bits x (8 * t) 8))

/-- `1.0` as a float's bits. -/
def one : Nat := 0x3F800000

/-- The host asks for no cast: it passes `noop`, and the float there is 1. PyTorch does so for a weight already cast in
an earlier microbatch (te:pytorch/module/base.py:1049, te:pytorch/quantization.py:530–536). -/
def Skipped (ℓ : KLaunch) (d : KDecoded) : Prop := noop ℓ ≠ 0 ∧ Holds ℓ d (noop ℓ) one

/-! ## The contract -/

/-- **What TransformerEngine's host establishes about a launch.** -/
def Contract (ℓ : KLaunch) (d : KDecoded) : Prop :=
  -- The front end's launch (`KLaunch.Admits`): PTX's ranges, the entry's `.maxntid 128`, seven arguments of 8 bytes,
  -- disjoint allocations. CUDA refuses a launch outside PTX's ranges, so none runs.
  ℓ.Admits d ∧
  -- 128 threads a block (te:common/cast/fp8/quantize_fp8.cuh:42, :248, :392), launched with no cluster shape (:403), so
  -- clusters of one block (S:1681–1685).
  ℓ.block = (128, 1, 1) ∧ ℓ.cluster = (1, 1, 1) ∧
  -- One block for each 16384 elements, and only whole blocks (:379–380, :384–385, :393; the host sends any other size
  -- to another kernel, :557–564). At least one: PyTorch returns before an empty cast
  -- (te:pytorch/csrc/quantizer.cpp:632, :987), and CUDA launches no empty grid.
  0 < N ℓ ∧ N ℓ % 16384 = 0 ∧ ℓ.grid = (N ℓ / 16384, 1, 1) ∧
  -- `input` and `output` are 16-byte aligned (:558–559, te:common/common.h:1182). The floats are at multiples of 4, as
  -- PyTorch and XLA place a `float` tensor; TransformerEngine checks no float's address.
  input ℓ % 16 = 0 ∧ output ℓ % 16 = 0 ∧ (∀ p ∈ [amax ℓ, scaleInv ℓ, scale ℓ, noop ℓ], p % 4 = 0) ∧
  -- `scaleInv` is always passed (:382).
  scaleInv ℓ ≠ 0 ∧
  -- What the kernel reads is allocated and holds values. `noop` is filled when it is made
  -- (te:pytorch/quantization.py:532–536). Asked for no cast, the kernel reads nothing else, and the scale may then be
  -- unwritten (te:pytorch/csrc/quantizer.cpp:1033–1034, te:common/recipe/current_scaling.cu:283). Otherwise `input` is
  -- the op's operand, contiguous (te:pytorch/csrc/extensions/cast.cpp:137–138), and `scale` starts at 1 and `amax` at 0
  -- (te:pytorch/quantization.py:1538–1551; JAX: te:jax/cpp_extensions/quantization.py:286–288, :885–889), or current
  -- scaling has computed `scale` and passes no `amax` (te:pytorch/csrc/quantizer.cpp:1020–1025).
  -- **No host line guarantees `amax`'s value on one path**: JAX's grouped cast under current scaling passes an `amax`
  -- that nothing initialized (te:jax/csrc/extensions/quantization.cpp:390–395 clears it for delayed scaling only,
  -- :421–423 passes it for both).
  (∀ p ∈ float? (noop ℓ), Held ℓ d p) ∧ (¬Skipped ℓ d → ∀ p ∈ read ℓ, Held ℓ d p) ∧
  -- What it writes is allocated: `output` has `input`'s shape (:552) and an FP8 number a byte, `scaleInv` and `amax`
  -- one float each (te:common/transformer_engine.cpp:81–85, :233–238).
  (∀ p ∈ written ℓ, ∀ j < p.2, (ℓ.allocLoc 1 (p.1 + j)).isSome) ∧
  -- What it writes shares no byte with anything else it is passed: each is its own tensor, `output` and `scaleInv` made
  -- for the cast (te:pytorch/csrc/quantizer.cpp:348, :366, :681, :699) or held by the FP8 tensor it updates (:556,
  -- :561), `amax` the recipe's (te:pytorch/quantization.py:1539–1551). JAX's are XLA's buffers.
  -- TransformerEngine checks no overlap.
  (written ℓ).Pairwise Apart ∧
  (∀ p ∈ written ℓ, ∀ q ∈ (input ℓ, 2 * N ℓ) :: float? (scale ℓ) ++ float? (noop ℓ), Apart p q)

/-! ## What the kernel computes: each number scaled and rounded to FP8, and the largest magnitude

Block `b` casts elements `16384·b …`, copying them into its shared memory and the results out by asynchronous copies.
Thread `i mod 128` of the block casts element `i`. Each of the block's four warps stores the maximum of its own
elements, and one warp reads the four and raises `amax` with their maximum.

`Output` says which write supplies every byte these results are read from. An execution `X` names its reads and writes:
`X.rf w l r` says that read `r` takes byte `l` from write `w`, `X.co w w'` that write `w'` comes after `w` where they
overlap, and `X.po r s` that one thread did `r` before `s`. The arithmetic is named, with nothing said of its accuracy:
`Cast`, `Magnitude`, `Larger` and `Reciprocal` are the kernel's instructions. Left out are the exchanges between a
warp's threads, which are no memory accesses, and the reads that only steer or synchronize (the arguments, `noop`, the
barriers). -/

/-- `v` is `fp8(y · x)` for a bf16 `x` and a float `y`: widened exactly, multiplied in f32, rounded to e4m3. A number
too large, an infinity included, gives e4m3's largest, and a NaN a NaN. A relation, as are the next three, since PTX
leaves a NaN's bits open. -/
def Cast (x y v : Nat) : Prop := ∃ f p, (AluOp.fcvt (.flt Float.bf16) Float.f32 1 1 .rn false false false).gives [x] f ∧
  (AluOp.flt .mul Float.f32 1 .rn false false).gives [y, f] p ∧
  (AluOp.fcvt (.flt Float.f32) Float.e4m3 1 1 .rn false false true).gives [p] v

/-- `v` is the float `|x|` for a bf16 `x`. -/
def Magnitude (x v : Nat) : Prop := ∃ f,
  (AluOp.fcvt (.flt Float.bf16) Float.f32 1 1 .rn false false false).gives [x] f ∧
    (AluOp.flt .abs Float.f32 1 .rn false false).gives [f] v

/-- `v` is the larger of the floats `a` and `b`, by `max.f32` in either order: where one is a NaN, the other. -/
def Larger (a b v : Nat) : Prop :=
  let max := AluOp.flt (.pick true false 2) Float.f32 1 .rn false false
  max.gives [a, b] v ∨ max.gives [b, a] v

/-- `v` is one over the float `y`, rounded: `rcp.rn.f32`. -/
def Reciprocal (y v : Nat) : Prop := (AluOp.flt .div Float.f32 1 .rn false false).gives [one, y] v

section
variable {I : Ids} {E : Type} (X : Exec I E)

/-- An asynchronous copy's write `v` puts in byte `m` what write `w` put in byte `l`. -/
def Copied (w : E) (l : I.Loc) (v : E) (m : I.Loc) : Prop := ∃ (r : E) (n : Nat) (i : E) (fp : List I.Loc),
  X.ev v = .unit i ⟨fp, .copy r⟩ ∧ (X.fp r)[n]? = some l ∧ fp[n]? = some m ∧ X.rf w l r

/-- Read `r` takes every byte from write `w`. -/
def From (w r : E) : Prop := ∀ l, X.In r l → X.rf w l r

/-- Write `w` is the last to byte `l`: what the kernel leaves there. -/
def Last (w : E) (l : I.Loc) : Prop := X.Writes w ∧ X.In w l ∧ ∀ w', X.In w' l → ¬X.co w w'

end

variable (ℓ : KLaunch) (d : KDecoded) {E : Type} (X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)

/-- Read `r` brings a thread element `i` of `input`: two bytes that an asynchronous copy took from the launch's memory.
-/
def Fetched (i : Nat) (r : E) : Prop := (X.fp r).length = 2 ∧ ∀ t < 2, ∃ s g w l, X.IsInit s ∧
  ℓ.allocLoc 1 (input ℓ + 2 * i + t) = some g ∧ Copied X s g w l ∧ (X.fp r)[t]? = some l ∧ X.rf w l r

/-- Read `r` returns the launch's four bytes at address `a`. -/
def Launched (a : Nat) (r : E) : Prop := (X.fp r).length = 4 ∧ ∀ t < 4, ∃ s g, X.IsInit s ∧
  ℓ.allocLoc 1 (a + t) = some g ∧ (X.fp r)[t]? = some g ∧ X.rf s g r

/-- `y` is the scale as the thread of store `s` read it before: the launch's float, or 1 where the host passes none. -/
def Scale (s : E) (y : Nat) : Prop :=
  if scale ℓ = 0 then y = one else ∃ r, X.po r s ∧ Launched ℓ X (scale ℓ) r ∧ X.rv r = .num y

/-- **Element `i` of `output` is element `i` of `input`, cast**: its final byte is copied from one store `s`, of `Cast`
of two numbers the thread of `s` read before, the element and the scale. -/
def Element (i : Nat) : Prop := ∃ s v l w m,
  X.fp s = [l] ∧ X.wv s = .num v ∧ Copied X s l w m ∧ ℓ.allocLoc 1 (output ℓ + i) = some m ∧ Last X w m ∧
  ∃ r x y, X.po r s ∧ Fetched ℓ X i r ∧ X.rv r = .num x ∧ Scale ℓ X s y ∧ Cast x y v

/-- **`v` is the largest magnitude among a set of elements**, each read as `Fetched` says: found from 0, taking in an
element or joining two sets' maxima at a time, in any order. A NaN is passed over, so it counts as 0. (`P` stands for
"found so far": the pairs of a set and its maximum that these three steps give, and no others.) -/
def Largest (S : Set Nat) (v : Nat) : Prop := ∀ P : Set Nat → Nat → Prop,
  P ∅ 0 →
  (∀ {S a i r x m v}, P S a → Fetched ℓ X i r → X.rv r = .num x → Magnitude x m → Larger a m v → P (insert i S) v) →
  (∀ {S T a b v}, P S a → P T b → Larger a b v → P (S ∪ T) v) →
  P S v

/-- **`v` is the largest magnitude in block `b`**; and for each of its four warps, one thread stores the largest among
the elements that warp casts, and a thread of the block reads it whole. -/
def BlockMax (b v : Nat) : Prop := Largest ℓ X {i | i / 16384 = b} v ∧
  ∀ k < 4, ∃ m s r, Largest ℓ X {i | i / 16384 = b ∧ i % 128 / 32 = k} m ∧ X.IsThread s ∧ X.wv s = .num m ∧
    X.ctaOf r = b ∧ (X.fp r).length = 4 ∧ From X s r

/-- **`amax` ends as the maximum of its old value and every block's**: the blocks update it once each, in some order, by
an atomic maximum with the block's own. The first update reads the launch's value, each later one the update before it,
and the last is what stays. (The maximum compares the floats' bits as signed integers. That compares the numbers, a
block's being no NaN and not negative, unless the old value is a NaN, which stays if its sign bit is 0.) -/
def Amax : Prop := ∃ us : List E, (us.map X.ctaOf).Perm (List.range ℓ.nctas) ∧
  (∀ u ∈ us, ∃ v, X.upd? u = some (.atom (.alu (.max 32 true)) [v] 4) ∧ BlockMax ℓ X (X.ctaOf u) v) ∧
  (∀ u ∈ us.head?, Launched ℓ X (amax ℓ) u) ∧ us.IsChain (From X) ∧
  ∀ u ∈ us.getLast?, ∀ t < 4, ∃ l, ℓ.allocLoc 1 (amax ℓ + t) = some l ∧ Last X u l

/-- **`scaleInv` ends as one over the scale**, by one store. -/
def ScaleInv : Prop := ∃ s v y, X.wv s = .num v ∧ Scale ℓ X s y ∧ Reciprocal y v ∧
  ∀ t < 4, ∃ l, ℓ.allocLoc 1 (scaleInv ℓ + t) = some l ∧ (X.fp s)[t]? = some l ∧ Last X s l

/-- **What an execution computes**: unless the host asks for no cast, every element cast, `amax` where the host passes
it, and `scaleInv`. The kernel writes no other byte of global memory, and none at all when the host asks for no cast. -/
def Output : Prop :=
  (¬Skipped ℓ d → (∀ i < N ℓ, Element ℓ X i) ∧ (amax ℓ ≠ 0 → Amax ℓ X) ∧ ScaleInv ℓ X) ∧
  ∀ w l, X.Writes w → ¬X.IsInit w → X.In w l → X.space l = .global →
    ¬Skipped ℓ d ∧ ∃ p ∈ written ℓ, ∃ j < p.2, ℓ.allocLoc 1 (p.1 + j) = some l

/-- The kernel's claim, and what every complete execution of every launch the contract admits computes. -/
def Goal : Prop :=
  KernelClaim text Contract ∧
  ∀ ℓ d, decodeKernelText text = .ok d → Contract ℓ d →
    ∀ runs, (ℓ.prog d).Runs runs → (ℓ.prog d).Complete runs →
      ∀ (E : Type) (X : Exec _ E), (ℓ.prog d).Executes runs X → X.Admitted → Output ℓ d X

/-! ## Three launches the contract admits

Llama-3.1-70B's linear layers in FP8 (hidden size 8192, MLP size 28672): the 8192 × 8192 input of a layer at 8192 tokens
under delayed scaling, 4096 blocks; the 28672 × 8192 weight of its MLP in a later microbatch, 14336 blocks, `noop`
asking for no cast; and the smallest cast, one block, under current scaling, with no `amax`. -/

/-- A float with bits `x` at address `a`, or none where `a` is 0. -/
def floatAlloc (a x : Nat) : List Alloc :=
  if a = 0 then [] else [⟨a, 4, fun t => some (Fin.ofNat 256 (bits x (8 * t) 8))⟩]

/-- **TransformerEngine's launch** for `n` elements, `amax` and `noop` at the addresses given, the float at `noop`
having bits `x`: `input` at `2^32`, `output` at `2^34` and `scaleInv` at `2^36`, both unwritten, and `scale` at `2^37`,
1. -/
def launch (n amax noop x : Nat) : KLaunch :=
  { grid := (n / 16384, 1, 1), block := (128, 1, 1), dyn := 0,
    args := [2 ^ 32, 2 ^ 34, amax, 2 ^ 36, 2 ^ 37, n, noop],
    allocs := [⟨2 ^ 32, 2 * n, fun _ => some 0⟩, ⟨2 ^ 34, n, fun _ => none⟩, ⟨2 ^ 36, 4, fun _ => none⟩] ++
      floatAlloc (2 ^ 37) one ++ floatAlloc amax 0 ++ floatAlloc noop x }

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
    (hA : A ∈ ℓ.allocs) {n : Nat} (hlo : A.base ≤ n) (hhi : n < A.base + A.size) :
    ∃ i, ℓ.allocs[i]? = some A ∧ ℓ.allocLoc 1 n = some (.heap i (n - A.base)) := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hA
  refine ⟨i, hi, ?_⟩
  unfold KLaunch.allocLoc
  simp only [Nat.mod_one, ↓reduceIte]
  refine launch_findSome (a := (A, i)) (by simp only [ite_eq_left_iff]; exact fun h => absurd ⟨hlo, hhi⟩ h)
    (List.mk_mem_zipIdx_iff_getElem?.2 hi) ?_
  rintro ⟨A', k⟩ hk hne
  have hk' := List.mk_mem_zipIdx_iff_getElem?.1 hk
  have hd := launch_disjoint hpw k i A' A hk' hi fun e => by subst e; rw [hi] at hk'; cases hk'; exact hne rfl
  simp only [ite_eq_right_iff]
  exact fun h => absurd h (by omega)

/-- A buffer that is one allocation is allocated, and holds values where the allocation starts with some. -/
theorem launch_buffer {ℓ : KLaunch} {d : KDecoded}
    (hpw : ℓ.allocs.Pairwise fun A A' => A.base + A.size ≤ A'.base ∨ A'.base + A'.size ≤ A.base) {p : Nat × Nat}
    {A : Alloc} (hA : A ∈ ℓ.allocs) (hp : (A.base, A.size) = p) : ∀ j < p.2, (ℓ.allocLoc 1 (p.1 + j)).isSome ∧
      ((∀ b, (A.init b).isSome) → (ℓ.allocLoc 1 (p.1 + j)).any (ℓ.init d · != .leftover)) := by
  subst hp
  intro j hj
  obtain ⟨i, hi, hl⟩ := launch_allocLoc hpw hA (n := A.base + j) (by omega) (by simpa using hj)
  refine ⟨by simp [hl], fun hs => ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hs (A.base + j - A.base))
  simp only [Nat.add_sub_cancel_left] at hv
  simp [hl, KLaunch.init, Loc.init, hi, hv]

/-- A float the launch passes is an allocation of its own, starting with values. -/
theorem launch_float {a x : Nat} {p : Nat × Nat} (hp : p ∈ float? a) :
    ∃ A ∈ floatAlloc a x, (A.base, A.size) = p ∧ ∀ b, (A.init b).isSome := by
  unfold float? at hp; unfold floatAlloc
  split at hp <;> simp_all

/-- Each buffer the kernel reads is one of the launch's allocations, starting with values. -/
theorem launch_read {n a o x : Nat} {p : Nat × Nat} (hp : p ∈ read (launch n a o x)) :
    ∃ A ∈ (launch n a o x).allocs, (A.base, A.size) = p ∧ ∀ b, (A.init b).isSome := by
  simp only [read, launch, input, N, scale, noop, amax, List.getD_cons_zero, List.getD_cons_succ, List.mem_append,
    List.mem_cons] at hp ⊢
  rcases hp with ((rfl | hp) | hp) | hp
  · exact ⟨_, .inl (.inl (.inl (.inl rfl))), rfl, fun _ => rfl⟩
  · obtain ⟨A, hA, h⟩ := launch_float (x := one) hp; exact ⟨A, .inl (.inl (.inr hA)), h⟩
  · obtain ⟨A, hA, h⟩ := launch_float (x := x) hp; exact ⟨A, .inr hA, h⟩
  · obtain ⟨A, hA, h⟩ := launch_float (x := 0) hp; exact ⟨A, .inl (.inr hA), h⟩

/-- Each buffer the kernel writes is one of the launch's allocations. -/
theorem launch_written {n a o x : Nat} {p : Nat × Nat} (hp : p ∈ written (launch n a o x)) :
    ∃ A ∈ (launch n a o x).allocs, (A.base, A.size) = p := by
  simp only [written, launch, output, N, scaleInv, amax, List.getD_cons_zero, List.getD_cons_succ, List.mem_append,
    List.mem_cons] at hp ⊢
  rcases hp with rfl | rfl | hp
  · exact ⟨_, .inl (.inl (.inl (.inr (.inl rfl)))), rfl⟩
  · exact ⟨_, .inl (.inl (.inl (.inr (.inr (.inl rfl))))), rfl⟩
  · obtain ⟨A, hA, h, _⟩ := launch_float (x := 0) hp; exact ⟨A, .inl (.inr hA), h⟩

end Lachesis.Cast
