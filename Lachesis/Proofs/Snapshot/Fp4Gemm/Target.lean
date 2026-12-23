import Proofs.Snapshot.Fp4Gemm.Contract

/-! # What the kernel computes

`Output` is proved of every complete execution. -/
namespace Lachesis.Fp4
open Front

/-- Byte `c` of line `i` of the operand at `base`, row `i` of `A` (`lines = M`) or of `B` (`lines = N`): the line's numbers
`2·c` and `2·c + 1`. None past the matrix's edge, where a tile is padded. -/
def two (ℓ : KLaunch) (base lines i c : Nat) : Option Loc :=
  if i < lines ∧ 2 * c < K ℓ then ℓ.allocLoc 1 (base + K ℓ / 2 * i + c) else none

/-- The byte of the scale factor that line `i` of an operand has for its `b`-th 16 numbers, in the factors at `base`, as
vLLM's `swizzle_blockscale` lays them out (vllm:…/utils/nvfp4_utils.py:51–53): chunks of 512 bytes, each for 128 lines by 4
factors, and in a chunk 16 bytes for each of 32 lines, holding the 4 factors of that line and of the lines 32, 64 and 96 past
it. Past the last line or number, but in a chunk, it is the quantizer's padding; none past the last chunk. -/
def scale (ℓ : KLaunch) (base lines i b : Nat) : Option Loc :=
  if i / 128 < tiles lines 128 ∧ b / 4 < tiles (K ℓ) 64 then
    ℓ.allocLoc 1 (base + 512 * (tiles (K ℓ) 64 * (i / 128) + b / 4) + 16 * (i % 32) + 4 * (i % 128 / 32) + b % 4)
  else none

/-- **The epilogue's arithmetic**, `bf16(alpha · x)`: element `v` that `mul.f32` and `cvt.rn.bf16x2.f32` can give from sum `x`
and scale `a`. A relation, since PTX leaves a NaN's bits open. -/
def Scaled (x a v : Nat) : Prop := ∃ p, (AluOp.flt .mul Float.f32 1 .rn false false).gives [a, x] p ∧
  (AluOp.fcvt (.flt Float.f32) Float.bf16 1 1 .rn false false false).gives [p] v

section
variable {I : Ids} {E : Type} (X : Exec I E)

/-- Write `q.1` puts in its byte `q.2` byte `p.2` of write `p.1`, unchanged: it copies a read of that byte, as an
asynchronous copy does, or as a thread does that later stores the number it loaded. -/
def Copies (p q : E × I.Loc) : Prop := ∃ (r : E) (n : Nat), X.rf p.1 p.2 r ∧ X.Writes q.1 ∧
  (X.fp r)[n]? = some p.2 ∧ (X.fp q.1)[n]? = some q.2 ∧
    ((∃ i fp, X.ev q.1 = .unit i ⟨fp, .copy r⟩) ∨ X.po r q.1 ∧ X.wv q.1 = X.rv r)

/-- **Byte `n` of read `r` is the launch's byte `g`**, through any number of copies, or, where `g` is none, padding: a
zero that a tile load fills in past its tensor's edge. -/
def Supplied (r : E) (n : Nat) (g : Option I.Loc) : Prop := ∃ w l, (X.fp r)[n]? = some l ∧ X.rf w l r ∧
  match g with
  | some g => ∃ s, X.IsInit s ∧ X.In s g ∧ Relation.ReflTransGen (Copies X) (s, g) (w, l)
  | none => ∃ i fp, X.asyncOp i = some .bulkMb ∧ X.ev w = .unit i ⟨fp, .write .weak 0⟩

/-- **The four bytes of cell `n` of read `r`, in Tensor Memory, are the launch's bytes `g 0 … g 3`** or padding (`Supplied`): a
copy from shared memory, `tcgen05.cp`, wrote the cell from four consecutive bytes that it read. -/
def Filled (r : E) (n : Nat) (g : Nat → Option I.Loc) : Prop := ∃ w l c j, (X.fp r)[n]? = some l ∧ X.rf w l r ∧
  (∃ i fp, X.ev w = .unit i ⟨fp, .copy c⟩) ∧ (X.fp w)[j]? = some l ∧ (X.fp c).length = 4 * (X.fp w).length ∧
  ∀ t < 4, Supplied X c (4 * j + t) (g t)

/-- The thread of `e` made read `r` before `e`, itself or by an asynchronous operation it had issued. -/
def Earlier (r e : E) : Prop := X.po r e ∨ ∃ i, X.issueOf r = some i ∧ X.po i e

end

variable (ℓ : KLaunch) (d : KDecoded) {E : Type} (X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)

/-- **Write `w` is the running sum of a 128 × 256 block of `A · Bᵀ`**, rows `128·m …` by columns `256·n …`, over the first
`q` groups of 64 terms: one CTA's half of what an MMA of the pair writes. It is the result, row by row, of an MMA that read,
for the last of these groups, the block's rows of `A` and of `B` (`B`'s in two halves, one in each CTA of the pair), 32 bytes
each, and every such row's 4 scale factors, one cell of Tensor Memory a row (`B`'s four times over, a copy for every 32 of
`A`'s rows), and, where there are groups before it, every element of the running sum over those. -/
def Summed (m n : Nat) : Nat → E → Prop
  | 0, _ => False
  | q + 1, w => X.Writes w ∧ (X.fp w).length = 128 * 256 ∧ (∃ u dst shape, X.Issued w u (.mma dst shape)) ∧
    (∃ a, X.SameUnit a w ∧ X.operand? a = some .src ∧ (X.fp a).length = 128 * 32 ∧
      ∀ i < 128, ∀ c < 32, Supplied X a (32 * i + c) (two ℓ (tensor ℓ d 2) (M ℓ) (128 * m + i) (32 * q + c))) ∧
    (∀ h < 2, ∃ b, X.SameUnit b w ∧ X.operand? b = some .src ∧ (X.fp b).length = 128 * 32 ∧ X.ctaOf b % 2 = h ∧
      ∀ j < 128, ∀ c < 32,
        Supplied X b (32 * j + c) (two ℓ (tensor ℓ d 4) (N ℓ) (256 * n + 128 * h + j) (32 * q + c))) ∧
    (∃ s, X.SameUnit s w ∧ X.operand? s = some .tmem ∧ (X.fp s).length = 128 ∧
      ∀ i < 128, Filled X s i fun t => scale ℓ (tensor ℓ d 6) (M ℓ) (128 * m + i) (4 * q + t)) ∧
    (∃ s, X.SameUnit s w ∧ X.operand? s = some .tmem ∧ (X.fp s).length = 4 * 256 ∧
      ∀ p < 4, ∀ j < 256, Filled X s (256 * p + j) fun t => scale ℓ (tensor ℓ d 8) (N ℓ) (256 * n + j) (4 * q + t)) ∧
    if q = 0 then ∀ c, X.SameUnit c w → X.operand? c ≠ some .acc
    else ∃ c v, X.SameUnit c w ∧ X.operand? c = some .acc ∧ Summed m n q v ∧ X.fp c = X.fp w ∧ X.fp v = X.fp w ∧
      ∀ l, X.In c l → X.rf v l c

/-- **`out`'s element `(i, j)` is the whole sum for `A`'s row `i` and `B`'s row `j`, scaled**: each of its two final bytes
is copied from one store `s`, which stores `Scaled` of two numbers its thread read before: the element's sum over all `K`
terms, and `alpha`. (`s` stores two neighbouring elements in 4 bytes.) -/
def Element (i j : Nat) : Prop := ∃ s v, X.wv s = .num v ∧
  (∀ t < 2, ∃ l l' w, ℓ.allocLoc 1 ((written ℓ d).1 + 2 * (N ℓ * i + j) + t) = some l ∧
    (X.fp s)[2 * (j % 2) + t]? = some l' ∧ Relation.ReflTransGen (Copies X) (s, l') (w, l) ∧
    X.Writes w ∧ ∀ w', X.In w' l → ¬X.co w w') ∧
  ∃ c a x y, Earlier X c s ∧ Earlier X a s ∧ X.rv c = .num x ∧ X.rv a = .num y ∧
    Scaled x y (bits v (16 * (j % 2)) 16) ∧
    (∃ q sum l, K ℓ ≤ 64 * q ∧ Summed ℓ d X (i / 128) (j / 256) q sum ∧
      (X.fp sum)[256 * (i % 128) + j % 256]? = some l ∧ X.fp c = [l] ∧ X.rf sum l c) ∧
    ∀ t < 4, Supplied X a t (ℓ.allocLoc 1 (alpha ℓ + t))

/-- **What an execution computes**: every element of `out` is its scaled sum; every MMA, on padding too, adds one group of
terms to one block's running sum; and the kernel writes no other byte of global memory. -/
def Output : Prop :=
  (∀ i < M ℓ, ∀ j < N ℓ, Element ℓ d X i j) ∧
  (∀ w u dst shape, X.Writes w → X.Issued w u (.mma dst shape) → ∃ m n q, Summed ℓ d X m n q w) ∧
  ∀ w l, X.Writes w → ¬X.IsInit w → X.In w l → X.space l = .global →
    ∃ t < (written ℓ d).2, ℓ.allocLoc 1 ((written ℓ d).1 + t) = some l

end Lachesis.Fp4
