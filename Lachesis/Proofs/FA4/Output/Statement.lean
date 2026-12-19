import Proofs.Kit.Value.Final
import Proofs.FA4.Point
import Proofs.FA4.Output
import Proofs.Exist.Fit
import Model.Approx

/-!
# FA4's output claim

**The claim** (`claim`): for the code `kernels/fa4-1cta.ptx` decodes to, every launch FA4's contract admits
(`Contract`, unchanged) with the host's `seqQ ℓ < 2^31` and inputs meeting `TileInputs`, in every admitted execution of complete runs (`Runs` as well as
`Complete`, as `Prog.Safe` quantifies: `Met` makes a meeting read the lanes' offers, and the correction's rescale
turns on a `vote.sync.ballot`, K:4208, the tile's coordinates on `shfl.sync`, K:53–57), each O element the
kernel stores lies within `Precision.half.error B κ A M` of exact attention over the reals (`attnO`), and each
LSE element within `logError B κ + 2⁻²² |LSE*|` of the exact log-sum-exp (`attnL`), both computed on the inputs'
decoded `.f16` values and the decoded `.f32` scale (parameter 9). Finiteness and both estimates require a row
budget `κ ≤ 2¹⁰`.
Each final word must exist uniquely even on rows with no such κ. `realizable` adds that a complete run with an admitted execution exists, without which `output` could
hold of an empty set. With `safe` (`Proofs/FA4/Statement.lean`) the three are the kernel's `claim` (the package's `README.md`).

**The bound.** For B = ⌈n/128⌉ blocks of n keys (parameter 1), A the attention-weighted mean of |V| in
the output column (`meanAbsV`) and M any upper bound on that column's |V|, the O error is at most
`(3·2⁻¹¹ + (B + κ)·2⁻¹⁷)·A + 5B·2⁻²⁰·M + 2⁻²⁵`. P's relative rounding, the exponentials, the D15
accumulation with rescaling and the final normalization and conversion are charged against A. Rounding
P to half also costs up to 2⁻²⁵ per key regardless of its weight. This floor and the small absolute
terms use M. Since A ≤ M, the former `epsO · M + 2⁻²⁵` estimate follows. The LSE coefficient is
`logError B κ = 2⁻¹³ + B·2⁻¹⁹ + κ·2⁻¹⁸`.

**Score size.** `keyA` and `keyB` have equal exact scores and different D15 results.
The old sum of absolute products missed the window set by a subnormal half. `Numerics.fused` uses the raw exponent
of every nonzero term. A subnormal half has raw exponent −14, so `size` charges at least 2⁻¹⁴ per nonzero operand.
Zeros cannot set the window. The reference uses the actual decoded values throughout. This changes only the
size used to qualify an error estimate, leaving `Values`, the scale range and both error coefficients unchanged.

`elemAddr` exposes the address of a single element. `tile_byte` in `Output/InputLayout.lean` relates it to
the actual byte pairs in `Tmap.bytes`, including clipping and swizzling.
-/

namespace Lachesis.FA4.Out

open Lachesis Lachesis.Front
open Lachesis.Float (Fmt f16 f32)

/-! ## The inputs' values -/

/-- Global byte `n`'s value when the kernel starts (`KLaunch.init`), 0 where it holds none (no allocation, or leftover
contents, which `Contract.inputs` excludes for every byte a load reads). -/
def initByte (ℓ : KLaunch) (d : KDecoded) (n : Nat) : Nat :=
  match (ℓ.allocLoc 1 n).map (ℓ.init d) with
  | some (.num v) => v
  | _ => 0

/-- The global address of map `m`'s element at coordinates `xs`, one per axis from axis 0, when each lies within its
axis: the address `Tmap.bytes` gives that element (S:4478–4536); none out of bounds, where a load reads nothing and
writes zeros (S:4520–4527). -/
def elemAddr (m : Tmap) (xs : List Nat) : Option Nat :=
  if xs.length = m.axes.length ∧ (xs.zip m.axes).all (fun p => decide (p.1 < p.2.size)) then
    some (m.base + ((xs.zip m.axes).map fun p => p.1 * p.2.stride).sum)
  else none

/-- The 16-bit word of parameter `i`'s map's element at `xs`, its two bytes when the kernel starts, least significant
first; 0 out of bounds, as the tensor copy fills it. -/
def word16 (ℓ : KLaunch) (d : KDecoded) (i : Nat) (xs : List Nat) : Nat :=
  match (mapAt ℓ d i).bind (elemAddr · xs) with
  | some a => initByte ℓ d a + 256 * initByte ℓ d (a + 1)
  | none => 0

/-- The real value of bits `w` of format `f` (`Fmt.ex`, `Ex.toRat`: 0 for a NaN or an infinity, which `Values` and the
conclusion exclude where read). -/
noncomputable def val (f : Fmt) (w : Nat) : ℝ := ((f.ex false w).toRat : ℝ)

/-- Map `a`'s element read in format `f` (`.f16` in FA4, `.bf16` in the causal kernel; maps 5, 6 and 7 are Q, K and
V in both, FA4's K:40–42) at sequence row `r`, head-dimension index `k`, head `h` and batch `b`: the coordinates every
load of the kernels gives, `k` on axis 0 and `r` on axis 1 (FA4's K:376, :384, :446, :454, …). K and V share Q's
head: neither kernel reads a head ratio. -/
noncomputable def input (f : Fmt) (ℓ : KLaunch) (d : KDecoded) (a r k h b : Nat) : ℝ :=
  val f (word16 ℓ d a [k, r, h, b])

/-- The key count the kernel masks to (parameter 1, bytes 0–3, K:36; its mask, K:1495–1531) and the scale it multiplies
scores by before `ex2` (parameter 9, K:44; K:2164, :2167): `softmax_scale · log₂ e` as the host rounds it. -/
def seqK (ℓ : KLaunch) : Nat := arg ℓ 1 0 4
noncomputable def scale (ℓ : KLaunch) : ℝ := val f32 (arg ℓ 9 0 4)

/-! ## Exact attention over the reals -/

/-- The score of query row `i` against key `j`: the exact dot product over the 128 head-dimension elements. -/
noncomputable def score (f : Fmt) (ℓ : KLaunch) (d : KDecoded) (i j h b : Nat) : ℝ :=
  ∑ k ∈ Finset.range 128, input f ℓ d 5 i k h b * input f ℓ d 6 j k h b

/-- Magnitude charged to a nonzero operand for D15's raw exponent window (`Fmt.decode`, `Numerics.fused`). -/
noncomputable def charge (x : ℝ) (floor : ℝ) : ℝ := if x = 0 then 0 else max |x| floor

/-- A score's size bounds both its absolute product sum and each nonzero product's raw leading place: each nonzero
operand is charged at least its format's smallest normal `2^(1 − bias)`, the raw exponent D15 gives a subnormal
(2⁻¹⁴ for `.f16`, 2⁻¹²⁶ for `.bf16`). The sum is floored at `floor`: the causal kernel takes 2⁻¹²⁶, `.f32`'s smallest
normal, which its `.bf16` products can undercut; `.f16` products cannot (the least is 2⁻⁴⁸), and FA4 takes 0. -/
noncomputable def size (f : Fmt) (floor : ℝ) (ℓ : KLaunch) (d : KDecoded) (i j h b : Nat) : ℝ :=
  max floor (∑ k ∈ Finset.range 128,
    charge (input f ℓ d 5 i k h b) (2 ^ (1 - (f.exponentBias : ℤ))) *
      charge (input f ℓ d 6 j k h b) (2 ^ (1 - (f.exponentBias : ℤ))))

/-- The weight `2^(c · s)`, base 2 as the kernel exponentiates (`ex2`). -/
noncomputable def weight (f : Fmt) (ℓ : KLaunch) (d : KDecoded) (i j h b : Nat) : ℝ :=
  (2 : ℝ) ^ (scale ℓ * score f ℓ d i j h b)

/-- Normalize the weighted sum on the row's retained prefix. Both kernels apply this to V and to |V|. -/
noncomputable def mean (n : Nat) (w v : Nat → ℝ) : ℝ :=
  (∑ j ∈ Finset.range n, w j * v j) / (∑ j ∈ Finset.range n, w j)

/-- Exact attention's element `e` of row `i` over the row's first `n` keys (FA4's `seqK`, the causal kernel's `kept`):
the weighted mean of V's column. -/
noncomputable def attnO (f : Fmt) (ℓ : KLaunch) (d : KDecoded) (n i e h b : Nat) : ℝ :=
  mean n (fun j => weight f ℓ d i j h b) (fun j => input f ℓ d 7 j e h b)

/-- The same attention weights applied to the magnitudes of the V entries. -/
noncomputable def meanAbsV (f : Fmt) (ℓ : KLaunch) (d : KDecoded) (n i e h b : Nat) : ℝ :=
  mean n (fun j => weight f ℓ d i j h b) (fun j => |input f ℓ d 7 j e h b|)

/-- Exact log-sum-exp of row `i` over its first `n` keys, natural log of the weights' sum (`ln Σ e^{σ s}` when
`c = σ log₂ e`). -/
noncomputable def attnL (f : Fmt) (ℓ : KLaunch) (d : KDecoded) (n i h b : Nat) : ℝ :=
  Real.log (∑ j ∈ Finset.range n, weight f ℓ d i j h b)

/-! ## The bound -/

/-- The largest of f(0), …, f(n−1). Only the empty range has a default. -/
noncomputable def maxOver (n : Nat) (f : Nat → ℝ) : ℝ :=
  if h : (Finset.range n).Nonempty then (Finset.range n).sup' h f else 0

theorem maxOver_spec {n : Nat} (hn : 0 < n) (f : Nat → ℝ) :
    (∃ j < n, maxOver n f = f j) ∧ ∀ j < n, f j ≤ maxOver n f := by
  have h : (Finset.range n).Nonempty := ⟨0,Finset.mem_range.mpr hn⟩
  rw [maxOver,dite_eq_left h]
  obtain ⟨j,hj,hj'⟩ := Finset.exists_mem_eq_sup' h f
  exact ⟨⟨j,Finset.mem_range.mp hj,hj'⟩,fun _ hi => Finset.le_sup' f (Finset.mem_range.mpr hi)⟩

theorem le_maxOver {n j : Nat} {f : Nat → ℝ} (hj : j < n) : f j ≤ maxOver n f :=
  (maxOver_spec (Nat.zero_lt_of_lt hj) f).2 j hj

/-- The row budget of query row `i` at head `h` and batch `b` over its first `n` keys: the largest scaled score size
`c · size`. The error estimates hold on rows with κ ≤ 2¹⁰. -/
noncomputable def κ (f : Fmt) (floor : ℝ) (ℓ : KLaunch) (d : KDecoded) (n i h b : Nat) : ℝ :=
  maxOver n fun j => scale ℓ * size f floor ℓ d i j h b

/-- The largest |V| in output column `e` over the first `n` keys at head `h` and batch `b`: the bound's M. -/
noncomputable def maxV (f : Fmt) (ℓ : KLaunch) (d : KDecoded) (n e h b : Nat) : ℝ :=
  maxOver n fun j => |input f ℓ d 7 j e h b|

/-- A complete execution of this program with valid meetings and scheduling.
Dropping Runs would leave the warp votes unconstrained. Admission of the
memory behavior is the separate model judgment `X.Admitted`. -/
def CompleteExecution (ℓ : KLaunch) (d : KDecoded) {E : Type} (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop :=
  ∃ runs, (ℓ.prog d).Runs runs ∧ (ℓ.prog d).Complete runs ∧ (ℓ.prog d).Executes runs X

/-- The two global bytes of O at the indicated logical index. -/
def oBytes (ℓ : KLaunch) (d : KDecoded) (i e h b : Nat) : Option (List Loc) :=
  ((mapAt ℓ d 8).bind (elemAddr · [e,i,h,b])).bind (bytesAt ℓ · 2)

/-- The packed conversions before PV and after normalization share the
same unit roundoff and absolute rounding floor. The two budget inequalities
are discharged independently for each format. The first pays for relative
error in the mean, the second for the 128 per-block probability conversions,
the measured accumulation window and the rescale. -/
structure Precision where
  unit : ℝ
  absolute : ℝ
  base : ℝ
  block : ℝ
  lower : 1/2^11 ≤ unit
  upper : unit ≤ 1/2^8
  nonneg : 0 ≤ absolute
  ceiling : absolute ≤ 1/2^25
  budget : 0.00027 + 2.105*unit ≤ base
  allowance : 0.00000056 + 133*absolute ≤ block/2^20

noncomputable def Precision.half : Precision :=
  ⟨1/2^11, 1/2^25, 3/2^11, 5, le_rfl, by norm_num, by norm_num, le_rfl,
    by norm_num, by norm_num⟩

noncomputable def Precision.bfloat : Precision :=
  ⟨1/2^8, 1/2^134, 9/2^10, 5/8, by norm_num, le_rfl, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- Absolute O error for B key blocks, row budget κ, weighted mean A and column bound M. -/
noncomputable def Precision.error (p : Precision) (B κ A M : ℝ) : ℝ :=
  (p.base + (B + κ) / 2^17) * A + p.block * B / 2^20 * M + p.absolute

/-- The coarser relative coefficient against M alone. -/
noncomputable def epsO (ℓ : KLaunch) (κ : ℝ) : ℝ := 3 / 2 ^ 11 + (2 * keys ℓ + κ) / 2 ^ 17

/-- Additive part of the log-sum-exp bound for B visits, computed entirely in f32. -/
noncomputable def logError (B κ : ℝ) : ℝ := 1 / 2 ^ 13 + B / 2 ^ 19 + κ / 2 ^ 18

/-! ## The premises on values -/

/-- **What the bound needs of the inputs read in format `f`**, beside `Contract`: each field the failure it prevents. -/
structure Values (f : Fmt) (ℓ : KLaunch) (d : KDecoded) : Prop where
  /-- The scale is finite and positive: zero makes every masked column `0 · (−∞)`, a NaN (K:2167), and so the MMA's
  output any value (D37); a negative one reverses the maximum's role. -/
  scale : (f32.ex false (arg ℓ 9 0 4)).pos = true
  /-- Every element of Q, K and V is finite: one nonfinite operand makes its MMA element any value (D37). -/
  finite : ∀ i ∈ [5, 6, 7], ∀ xs, (f.ex false (word16 ℓ d i xs)).fin = true
  /-- Q's and K's elements are at most `2¹⁶` in magnitude, so the unscaled `.f32` QK accumulation does not overflow;
  every finite `.f16` meets it, a finite `.bf16` need not. -/
  operands : ∀ i ∈ [5, 6], ∀ xs, |val f (word16 ℓ d i xs)| ≤ 2 ^ 16
  /-- V's elements are at most `2¹⁵` in magnitude, so O's conversion does not overflow (K:4740ff). -/
  magnitude : ∀ xs, |val f (word16 ℓ d 7 xs)| ≤ 2 ^ 15

/-- Q's, K's, V's and O's maps use the 128-byte swizzle, 16-byte atoms: the layout the MMA's shared-memory descriptors
name (FA4's high word 0x40004040, K:694–709: mode 2, S:39954–39961) and O's staging writes. `Contract` leaves the
swizzle open, safety holding at each; under another the MMA reads permuted operands. -/
structure Swizzled (ℓ : KLaunch) (d : KDecoded) : Prop where
  swizzle : ∀ i ∈ [5, 6, 7, 8], ∀ m ∈ mapAt ℓ d i, m.span = 128 ∧ m.atom = 16

/-- With the swizzle, the key range suffices for the tile proof, even when the maps clip a logical row or the scheduler
stops partway through the last batch. -/
structure TileShape (ℓ : KLaunch) (d : KDecoded) : Prop extends Swizzled ℓ d where
  /-- At least one key (with none the row sum is 0, the kernel writes O = 0 and LSE = −∞, K:4681, :5443, and the
  reference is undefined), and at most `2²⁰`, which bounds the bound's second-order terms (`⌈n/128⌉ ≤ 2¹³`). -/
  keys : 1 ≤ seqK ℓ ∧ seqK ℓ ≤ 2 ^ 20

/-- Premises of the general tile estimate. Whole-tensor coverage requires additional
shape information (`Shape` in `Proofs/FA4/Shape.lean`). -/
structure TileInputs (ℓ : KLaunch) (d : KDecoded) : Prop extends Values f16 ℓ d, TileShape ℓ d

/-! ## Reading the output -/

/-- **O's elements**: of each tile `t` the kernel runs, each of its 256 rows and 128 columns that lies in O's map
(its store's in-bounds elements, `Output.Writes`), holds exactly one word at the end. For every row budget `κ ≤ 2¹⁰`
of its row that word is a finite `.f16` within `Precision.half.error` of exact attention for every bound `M`
on its V column's magnitudes over the keys. -/
def OBound (ℓ : KLaunch) (d : KDecoded) {E : Type} (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop :=
  ∀ t < tiles ℓ, ∀ r < 256, ∀ e < 128, ∀ a ls,
    (mapAt ℓ d 8).bind (elemAddr · [e, 256 * query ℓ t + r, head ℓ t, batch ℓ t]) = some a → bytesAt ℓ a 2 = some ls →
    (∃ w < 2 ^ 16, Ends X ls w ∧ ∀ w', Ends X ls w' → w' = w) ∧ ∀ w < 2 ^ 16, Ends X ls w →
      ∀ κ : ℝ, κ ≤ 2 ^ 10 →
        (∀ j < seqK ℓ, scale ℓ * size f16 0 ℓ d (256 * query ℓ t + r) j (head ℓ t) (batch ℓ t) ≤ κ) →
        (f16.ex false w).fin = true ∧ ∀ M : ℝ, (∀ j < seqK ℓ, |input f16 ℓ d 7 j e (head ℓ t) (batch ℓ t)| ≤ M) →
        |val f16 w - attnO f16 ℓ d (seqK ℓ) (256 * query ℓ t + r) e (head ℓ t) (batch ℓ t)| ≤
          Precision.half.error (keys ℓ) κ (meanAbsV f16 ℓ d (seqK ℓ) (256 * query ℓ t + r) e (head ℓ t) (batch ℓ t)) M

/-- **LSE's elements**: each row below Q's count of each tile the kernel runs holds exactly one word at the end in
its four bytes (`lseAt`). For every row budget `κ ≤ 2¹⁰` that word is a finite `.f32` within `logError + 2⁻²² |LSE*|`
of the exact log-sum-exp. -/
def LBound (ℓ : KLaunch) (d : KDecoded) {E : Type} (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop :=
  ∀ t < tiles ℓ, ∀ r < 256, ∀ ls, 256 * query ℓ t + r < seqQ ℓ →
    bytesAt ℓ (lseAt ℓ (256 * query ℓ t + r) (head ℓ t) (batch ℓ t)) 4 = some ls →
    (∃ w < 2 ^ 32, Ends X ls w ∧ ∀ w', Ends X ls w' → w' = w) ∧ ∀ w < 2 ^ 32, Ends X ls w →
      ∀ κ : ℝ, κ ≤ 2 ^ 10 →
        (∀ j < seqK ℓ, scale ℓ * size f16 0 ℓ d (256 * query ℓ t + r) j (head ℓ t) (batch ℓ t) ≤ κ) →
        (f32.ex false w).fin = true ∧
        |val f32 w - attnL f16 ℓ d (seqK ℓ) (256 * query ℓ t + r) (head ℓ t) (batch ℓ t)| ≤
          logError (keys ℓ) κ + |attnL f16 ℓ d (seqK ℓ) (256 * query ℓ t + r) (head ℓ t) (batch ℓ t)| / 2 ^ 22

/-! ## The statements -/

/-- The output conclusion for one launch, kept separate from the host premise of `claim`
so `Sample.guard_witness` can test its necessity. -/
def output {d : KDecoded} (_hd : decodeKernelText text = .ok d) {ℓ : KLaunch} (_hc : Contract ℓ d)
    (_hv : TileInputs ℓ d) : Prop :=
    ∀ runs, (ℓ.prog d).Runs runs → (ℓ.prog d).Complete runs → ∀ (E : Type) (X : Exec (ids (Thread ℓ) Nat Nat Loc) E),
      (ℓ.prog d).Executes runs X → X.Admitted → OBound ℓ d X ∧ LBound ℓ d X

/-- Every launch satisfying the contract, where the kernel's tile copies read the maps the launch places
(`Exist.PlacedMaps`), has complete runs of all its threads and an admitted execution of those runs. -/
def realizable {d : KDecoded} (_hd : decodeKernelText text = .ok d) {ℓ : KLaunch} (_hc : Contract ℓ d) : Prop :=
  Exist.PlacedMaps (ℓ.prog d) → Realizable (ℓ.prog d)

/-- Safety and realizability apply to the entire contract. The output estimate also assumes `TileInputs` and the host's
`seqQ ℓ < 2^31` documented at `Contract.rows`. K:5444–5461 compares signed remaining counts before each
LSE store. The bound on the number of query blocks alone permits a negative count and a skipped row. -/
def claim {d : KDecoded} (hd : decodeKernelText text = .ok d) {ℓ : KLaunch} (hc : Contract ℓ d) : Prop :=
  (ℓ.prog d).Safe ∧ realizable hd hc ∧
    ∀ hv : TileInputs ℓ d, seqQ ℓ < 2 ^ 31 → output hd hc hv

end Lachesis.FA4.Out
