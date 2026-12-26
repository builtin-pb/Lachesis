import Kernels.Cast.Contract
import Proofs.Kit.Value.Final
import Proofs.Kit.Value.Round.Compare
import Mathlib.Data.EReal.Basic

namespace Lachesis.Float

/-- The real number that bits `w` of format `f` stand for (0 for a NaN or an infinity). -/
noncomputable def val (f : Fmt) (w : Nat) : ℝ := ((f.ex false w).toRat : ℝ)

/-- Where a value stands in the order of the maxima: a NaN gives way to everything, as `−∞` does. -/
noncomputable def level : Ex → EReal
  | .nan _ | .inf true => ⊥
  | .inf false => ⊤
  | .num s n d q => ((Ex.num s n d q).toRat : ℝ)

end Lachesis.Float

namespace Lachesis.Cast
open Front
open Lachesis.Float (bf16 f32 e4m3 Ex val level)

/-! ## What the kernel computes: each number scaled and rounded to FP8, and the largest magnitude

Block `b` casts elements `16384·b …`, copying them into its shared memory and the results out by asynchronous copies.
Thread `i mod 128` of the block casts element `i`. Each of the block's four warps stores the maximum of its own
elements, and one warp reads the four and raises `amax` with their maximum.

`Output` says which write supplies every byte these results are read from. An execution `X` names its reads and writes:
`X.rf w l r` says that read `r` takes byte `l` from write `w`, `X.co w w'` that write `w'` comes after `w` where they
overlap, and `X.po r s` that one thread did `r` before `s`. The arithmetic is named, with nothing said of its accuracy:
`Converts`, `Magnitude`, `Larger` and `Reciprocal` are the kernel's instructions. Left out are the exchanges between a
warp's threads, which are no memory accesses, and the reads that only steer or synchronize (the arguments, `noop`, the
barriers). -/

/-- `v` is `fp8(y · x)` for a bf16 `x` and a float `y`: widened exactly, multiplied in f32, rounded to e4m3. A number
too large, an infinity included, gives e4m3's largest, and a NaN a NaN. A relation, as are the next three, since PTX
leaves a NaN's bits open. -/
def Converts (x y v : Nat) : Prop := ∃ f p, (AluOp.fcvt (.flt Float.bf16) Float.f32 1 1 .rn false false false).gives [x] f ∧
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

/-- **Element `i` of `output` is element `i` of `input`, cast**: its final byte is copied from one store `s`, of `Converts`
of two numbers the thread of `s` read before, the element and the scale. -/
def Element (i : Nat) : Prop := ∃ s v l w m,
  X.fp s = [l] ∧ X.wv s = .num v ∧ Copied X s l w m ∧ ℓ.allocLoc 1 (output ℓ + i) = some m ∧ Last X w m ∧
  ∃ r x y, X.po r s ∧ Fetched ℓ X i r ∧ X.rv r = .num x ∧ Scale ℓ X s y ∧ Converts x y v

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

/-- The number in the `k` bytes at address `a` when the kernel starts, and that they end holding `w`. -/
def word (ℓ : KLaunch) (d : KDecoded) (a k : Nat) : Nat :=
  bytesNum ((List.range k).map fun j => ((ℓ.allocLoc 1 (a+j)).map (ℓ.init d)).getD .leftover)
def EndsWith (ℓ : KLaunch) {E : Type} (X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) (a k w : Nat) : Prop :=
  ∃ ls, bytesAt ℓ a k = some ls ∧ ∀ v, Ends X ls v ↔ v = w

/-- The scale: the launch's float, or 1 where the host passes none. -/
def scaleWord (ℓ : KLaunch) (d : KDecoded) : Nat := if scale ℓ = 0 then one else word ℓ d (scale ℓ) 4

/-- `x`, cut to what FP8 can hold at scale `S`: ±448/S. -/
noncomputable def clipped (S x : ℝ) : ℝ := max (-(448/S)) (min (448/S) x)

/-- **What the output is worth.** With `S` the scale, `w` what `scaleInv` ends as and `v` what an element of `output`
ends as: `v · w` is the element, clipped, to within 6 % or 0.001/S; an infinity becomes ±448 and a NaN a NaN. `amax`
ends as the largest of its old value, a magnitude, and the elements' magnitudes, a NaN counting for nothing. -/
def Accurate (ℓ : KLaunch) (d : KDecoded) {E : Type} (X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) : Prop :=
  let S := val f32 (scaleWord ℓ d)
  let x := fun i => bf16.ex false (word ℓ d (input ℓ + 2*i) 2)
  ∃ w, EndsWith ℓ X (scaleInv ℓ) 4 w ∧ (f32.ex false w).fin = true ∧
    (∀ i < N ℓ, ∃ v, EndsWith ℓ X (output ℓ + i) 1 v ∧ match x i with
      | .num .. => (e4m3.ex false v).fin = true ∧
          |val e4m3 v * val f32 w - clipped S (x i).toRat| ≤ max (6/100 * |clipped S (x i).toRat|) (1/1000 / S)
      | .inf neg => val e4m3 v = if neg then -448 else 448
      | .nan _ => e4m3.ex false v = .nan false) ∧
    (amax ℓ ≠ 0 → 0 ≤ level (f32.ex false (word ℓ d (amax ℓ) 4)) → ∃ A, EndsWith ℓ X (amax ℓ) 4 A ∧
      IsGreatest ({level (f32.ex false (word ℓ d (amax ℓ) 4))} ∪ {m | ∃ i < N ℓ, m = level ((x i).withSign false)}) (level (f32.ex false A)))

/-- What every complete execution leaves, including the error bound at a usable scale. -/
def Results : Prop := ∀ ℓ d, decodeKernelText text = .ok d → Contract ℓ d → ℓ.Admits d →
    ∀ runs, (ℓ.prog d).Runs runs → (ℓ.prog d).Complete runs →
      ∀ (E : Type) (X : Exec _ E), (ℓ.prog d).Executes runs X → X.Admitted →
        Output ℓ d X ∧ (¬Skipped ℓ d → (f32.ex false (scaleWord ℓ d)).fin = true →
          1/2^120 ≤ val f32 (scaleWord ℓ d) → Accurate ℓ d X)

end Lachesis.Cast
