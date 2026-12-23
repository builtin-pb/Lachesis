import Proofs.Snapshot.Fp8Gemm.Contract

/-! # What the kernel computes

The rest of this folder proves them of every complete
execution. -/
namespace Lachesis.Gemm.Result
open Front

/-- The address of the tensor whose map lies at byte `off` of the parameter block: `A` at 128, `B` at 384, `out` at
1664 (`Contract`). -/
def tensor (ℓ : KLaunch) (d : KDecoded) (off : Nat) : Nat := ((ℓ.maps.lookup (block d + off)).map (·.base)).getD 0

/-- The byte in global memory of entry `k` of line `i` of the operand at `base`: row `i` of `A` (`lines = M`), or column
`i` of `B` (`lines = N`). None past the matrix's edge, where a tile is padded. -/
def entry (ℓ : KLaunch) (base lines i k : Nat) : Option Loc :=
  if i < lines ∧ k < K ℓ then ℓ.allocLoc 1 (base + K ℓ * i + k) else none

/-- The byte in global memory of byte `t` of the float that `a_scales` or `b_scales`, at `base`, holds for line `i`: its
own, or the only one there is. -/
def scale (ℓ : KLaunch) (base : Nat) (perLine : Bool) (i t : Nat) : Option Loc :=
  ℓ.allocLoc 1 (base + 4 * (if perLine then i else 0) + t)

/-- The cluster at whose place in the grid the scheduler puts `out`'s element `(i, j)`, by its first CTA
(`Clusters.clu`): a cluster works 256 rows by 256 columns, along `x` and `y` as the raster order has them
(`hostGrid`). -/
def clusterOf (ℓ : KLaunch) (i j : Nat) : Nat :=
  let (m, n) := (2 * (i / 256), 2 * (j / 256))
  linearIndex ℓ.grid (if alongN (M ℓ) (N ℓ) then (n, m, 0) else (m, n, 0))

/-- **The epilogue's arithmetic**, `bf16(a · (b · x))`: element `v` that `mul.f32`, `mul.f32` and `cvt.rn.bf16x2.f32`
can give from sum `x`, row scale `a` and column scale `b`. A relation, since PTX leaves a NaN's bits open. -/
def Scaled (x a b v : Nat) : Prop :=
  let mul := AluOp.flt .mul Float.f32 1 .rn false false
  ∃ p q, mul.gives [b, x] p ∧ mul.gives [a, p] q ∧
    (AluOp.fcvt (.flt Float.f32) Float.bf16 1 1 .rn false false false).gives [q] v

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

/-- The thread of `e` made read `r` before `e`, itself or by an asynchronous operation it had issued. -/
def Earlier (r e : E) : Prop := X.po r e ∨ ∃ i, X.issueOf r = some i ∧ X.po i e

/-- **The thread of `e` started in cluster `c`, or had already read the scheduler's response handing it `c`'s work.**
The response is what a `try_cancel` wrote, read whole; its signal on an mbarrier, a write that also reads, is none. -/
def Given (e : E) (c : I.Clu) : Prop := X.cluOf e = c ∨ ∃ r w u q, X.IsThread r ∧ Earlier X r e ∧ X.Reads r ∧
  (∀ l, X.In r l → X.rf w l r) ∧ X.Issued w u (.tryCancel q) ∧ ¬X.Reads w ∧ X.answer q = some (some c)

end

variable (ℓ : KLaunch) (d : KDecoded) {E : Type} (X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)

/-- **Write `w` is the running sum of a 128 × 128 block of `A · B`**, rows `128·m …` by columns `128·n …`, over the
first `q` groups of 32 terms. It is the result, row by row, of an MMA whose thread the scheduler gave that block and
which read the block's rows of `A` and columns of `B` at the last of these groups (the columns in two halves, one in
each CTA of the pair) and, where there are groups before it, every element of the running sum over those. -/
def Summed (m n : Nat) : Nat → E → Prop
  | 0, _ => False
  | q + 1, w => X.Writes w ∧ (X.fp w).length = 128 * 128 ∧
    (∃ u dst shape, X.Issued w u (.mma dst shape) ∧ Given X u (clusterOf ℓ (128 * m) (128 * n))) ∧
    (∃ a, X.SameUnit a w ∧ X.operand? a = some .src ∧ (X.fp a).length = 128 * 32 ∧
      ∀ i < 128, ∀ k < 32, Supplied X a (32 * i + k) (entry ℓ (tensor ℓ d 128) (M ℓ) (128 * m + i) (32 * q + k))) ∧
    (∀ h < 2, ∃ b, X.SameUnit b w ∧ X.operand? b = some .src ∧ (X.fp b).length = 64 * 32 ∧ X.ctaOf b % 2 = h ∧
      ∀ j < 64, ∀ k < 32,
        Supplied X b (32 * j + k) (entry ℓ (tensor ℓ d 384) (N ℓ) (128 * n + 64 * h + j) (32 * q + k))) ∧
    if q = 0 then ∀ c, X.SameUnit c w → X.operand? c ≠ some .acc
    else ∃ c v, X.SameUnit c w ∧ X.operand? c = some .acc ∧ Summed m n q v ∧ X.fp c = X.fp w ∧ X.fp v = X.fp w ∧
      ∀ l, X.In c l → X.rf v l c

/-- **`out`'s element `(i, j)` is the whole sum for `A`'s row `i` and `B`'s column `j`, scaled**: each of its two final
bytes is copied from one store `s`, whose thread the scheduler gave the element, and which stores `Scaled` of three
numbers the thread read before: the element's sum over all `K` terms, `a_scales`' float for `i` and `b_scales`' for
`j`. (`s` stores two neighbouring elements in 4 bytes.) -/
def Element (i j : Nat) : Prop := ∃ s v, X.wv s = .num v ∧ Given X s (clusterOf ℓ i j) ∧
  (∀ t < 2, ∃ l l' w, ℓ.allocLoc 1 (tensor ℓ d 1664 + 2 * (N ℓ * i + j) + t) = some l ∧
    (X.fp s)[2 * (j % 2) + t]? = some l' ∧ Relation.ReflTransGen (Copies X) (s, l') (w, l) ∧
    X.Writes w ∧ ∀ w', X.In w' l → ¬X.co w w') ∧
  ∃ c a b x y z, Earlier X c s ∧ Earlier X a s ∧ Earlier X b s ∧
    X.rv c = .num x ∧ X.rv a = .num y ∧ X.rv b = .num z ∧ Scaled x y z (bits v (16 * (j % 2)) 16) ∧
    (∃ q sum l, K ℓ ≤ 32 * q ∧ Summed ℓ d X (i / 128) (j / 128) q sum ∧
      (X.fp sum)[128 * (i % 128) + j % 128]? = some l ∧ X.fp c = [l] ∧ X.rf sum l c) ∧
    (∀ t < 4, Supplied X a t (scale ℓ (word ℓ 1280 8) (word ℓ 1288 1 == 1) i t)) ∧
    ∀ t < 4, Supplied X b t (scale ℓ (word ℓ 1296 8) (word ℓ 1304 1 == 1) j t)

/-- **What an execution computes**: every element of `out` is its scaled sum; every MMA, on padding too, adds one group
of terms to one block's running sum; and the kernel writes no other byte of global memory. -/
def Output : Prop :=
  (∀ i < M ℓ, ∀ j < N ℓ, Element ℓ d X i j) ∧
  (∀ w u dst shape, X.Writes w → X.Issued w u (.mma dst shape) → ∃ m n q, Summed ℓ d X m n q w) ∧
  ∀ w l, X.Writes w → ¬X.IsInit w → X.In w l → X.space l = .global →
    ∃ t < 2 * M ℓ * N ℓ, ℓ.allocLoc 1 (tensor ℓ d 1664 + t) = some l

end Lachesis.Gemm.Result
