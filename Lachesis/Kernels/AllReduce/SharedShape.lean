import Kernels.AllReduce.Shared
import Kernels.AllReduce.TensorShape

/-! # Dynamic shared memory in each norm block

Row 0 holds sums, row 1 residuals, row 2 weights. Each thread owns
sixteen bytes at the same position in each row. -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} (H : History S C)

structure DynamicRows where
  tensors : H.Tensors
  sum : S.Thread → ℕ → H.E → Prop
  copy : S.Thread → ℕ → H.E → H.E → H.E → Prop
  load : S.Thread → ℕ → ℕ → H.E → Prop
  sums : ∀ {t d a}, sum t d a → 8 ≤ t.1.val%16 ∧ d < 4 ∧ ∃ q k v, H.X.ev a = .own t q k
    (.acc ⟨sharedBytes t.1.val t.2.1.val rowName (16*t.2.2.val+4*d) 4,.write .weak v⟩)
  copies : ∀ {t g i f a}, copy t g i f a → 8 ≤ t.1.val%16 ∧ (g=1 ∨ g=2) ∧
    (∃ q k, H.X.ev i = .own t q k (.issue .cpAsync)) ∧
    H.TensorRead (t.1.val/16) (t.1.val%8) (if g=1 then .residual else .gamma)
      ((if g=1 then 14336*t.2.1.val else 0)+16*t.2.2.val) 16 f ∧
    H.X.ev a = .unit i ⟨sharedBytes t.1.val t.2.1.val rowName (14336*g+16*t.2.2.val) 16,.copy f⟩
  loads : ∀ {t g d a}, load t g d a → 8 ≤ t.1.val%16 ∧ g < 3 ∧ d < 4 ∧ ∃ q k v, H.X.ev a = .own t q k
    (.acc ⟨sharedBytes t.1.val t.2.1.val rowName (14336*g+16*t.2.2.val+4*d) 4,.read .weak .ret v⟩)
  sum_once : ∀ {t d a b}, sum t d a → sum t d b → a = b
  copy_once : ∀ {t g i f a j e b}, copy t g i f a → copy t g j e b → a = b
  writes : ∀ {κ p o a}, H.X.Writes a → ¬H.X.IsInit a → H.X.In a (κ,.byte rowName p o) →
    (∃ t d, sum t d a) ∨ ∃ t g i f, copy t g i f a
  reads : ∀ {κ p o a}, H.X.Reads a → H.X.In a (κ,.byte rowName p o) → ∃ t g d, load t g d a
  stored : ∀ {t d e}, load t 0 d e → ∃ a, sum t d a ∧ H.X.po a e
  waited : ∀ {t g d e}, load t g d e → g ≠ 0 → ∃ i f a w q k,
    copy t g i f a ∧ H.X.ev w = .own t q k (.asyncWait (.group false (if g=1 then 1 else 0))) ∧
    H.X.CommitsBetween false i w ((if g=1 then 1 else 0)+1) ∧ H.X.po w e

end Lachesis.AllReduce.History
