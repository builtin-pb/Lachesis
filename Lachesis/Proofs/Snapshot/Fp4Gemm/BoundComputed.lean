import Proofs.Snapshot.Fp4Gemm.BoundCarried

/-! # What the bound asks of an execution beside its output

The inputs start as bytes, copies pass through bytes, what a matrix unit reads and what the output ends as are numbers. The
kernel's proof gives it of every complete execution (`BoundKernel`). -/
namespace Lachesis.Fp4.Numeric
open Front

variable (ℓ : KLaunch) (d : KDecoded) {E : Type} (X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)

/-- Location `l` starts as a byte. -/
def Known (l : Loc) : Prop := (∃ i j, l = .heap i j) ∧ ∃ m < 2^8, ℓ.init d l = .num m

structure Computed : Prop where
  admitted : X.Admitted
  /-- A copied number lies in a byte, or in a cell of Tensor Memory, which nothing copies on. -/
  bytes : ∀ p q m, Copies X p q → X.wv q.1 = .num m → (X.space q.2).bits = 8 ∨ ∀ s, ¬Copies X q s
  start : ∀ s l, X.IsInit s → X.In s l → X.fp s = [l] ∧ X.wv s = ℓ.init d l
  /-- `A`'s and `B`'s bytes, their factors' and `alpha`'s start as numbers. -/
  numbers : ∀ x ∈ [(tensor ℓ d 2,M ℓ),(tensor ℓ d 4,N ℓ)], ∀ i c l, two ℓ x.1 x.2 i c = some l → Known ℓ d l
  factors : ∀ x ∈ [(tensor ℓ d 6,M ℓ),(tensor ℓ d 8,N ℓ)], ∀ i b l, scale ℓ x.1 x.2 i b = some l → Known ℓ d l
  alpha : ∀ t < 4, ∃ l, ℓ.allocLoc 1 (alpha ℓ + t) = some l ∧ Known ℓ d l
  heap : ∀ i j, X.space (.heap i j) = .global
  final : ∀ w l, X.Writes w → X.In w l → X.space l = .global → (X.wv w).obj = false ∧ (X.fp w).Nodup
  /-- A matrix unit's operands are numbers: bytes of shared memory, and cells. -/
  shared : ∀ y, X.operand? y = some .src → (X.rv y).obj = false ∧ ∀ l, X.In y l → (X.space l).bits = 8
  cells : ∀ y, X.operand? y = some .tmem ∨ X.operand? y = some .acc → (X.rv y).obj = false ∧ ∀ l, X.In y l → (X.space l).bits = 32
  /-- What a copy into cells reads lies in bytes. -/
  fed : ∀ w l i fp r, X.In w l → (X.space l).bits = 32 → X.ev w = .unit i ⟨fp,.copy r⟩ → ∀ l', X.In r l' → (X.space l').bits = 8
  stores : ∀ r s l m, X.po r s → X.Writes s → X.In s l → X.wv s = .num m → (X.space l).bits = 8

end Lachesis.Fp4.Numeric
