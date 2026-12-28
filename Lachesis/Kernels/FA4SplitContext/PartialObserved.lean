import Kernels.FA4SplitContext.PartialInputs
import Kernels.FA4SplitContext.PartialRow
import Kernels.FA4SplitContext.PartialWords

/-! # Projecting the arithmetic of a forward tile onto one row and column -/

namespace Lachesis.FA4SplitContext.Partial
set_option maxRecDepth 4096
open Front
open FA4Causal (RowTale negInf)
open Corr.Fix (Final)
variable {c : Call} {p f a : Launched} {b i h e s x l : Nat} {X : Nat → Nat → Nat}

def Matched (c : Call) (k : KLaunch) (b i h s : Nat) (X : Nat → Nat → Nat) : Prop :=
  ∀ j < high c b s - low c b s, ∀ m < 64,
    let key := start (high c b s) j + m
    (key < c.nk b → Products 12 (input c k .q (c.q b+i) h) (input c k .k (c.k b+key) h)
      0 (X j m)) ∧ (c.nk b ≤ key → X j m = negInf)

/-- The decoded evidence for one partial component. The score
products need cover only the kept keys. -/
def Observed (c : Call) (k : KLaunch) (b i h e s x l : Nat) : Prop :=
  let lo := low c b s
  let hi := high c b s
  let last := hi-lo-1
  ∃ (T : RowTale) (X : Nat → Nat → Nat) (F : Final),
    Matched c k b i h s X ∧ Row T (k.arg 12) lo hi X (column c k b h e) ∧
    F.ref = T.top last ∧ F.total = T.sum last ∧
    F.vector (T.out last) x ∧ F.log (k.arg 12) l

theorem Matched.keys (hX : Matched c f.ℓ b i h s X)
    (H : Host c p f a) (hb : b < c.batch) (hs : s < c.count b) (m : Moderate c f.ℓ b i h) :
    ∀ j < high c b s - low c b s, Keyed (f.ℓ.arg 12) (stop c b s) (start (high c b s) j)
      (score c f.ℓ b i h) (size c f.ℓ b i h) (X j) := by
  intro j hj
  have eq := (limits H hb hs).2.2.2.2 j hj
  constructor
  · intro q hq live
    have at_ := (eq q hq).mp live
    exact H.score m at_ ((hX j hj q hq).1 at_)
  intro q hq skip
  exact (hX j hj q hq).2 (not_lt.mp (mt (eq q hq).mpr (not_lt.mpr skip)))

end Lachesis.FA4SplitContext.Partial
