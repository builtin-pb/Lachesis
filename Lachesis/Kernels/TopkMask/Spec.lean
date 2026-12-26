import Kernels.TopkMask.Contract
import Kernels.TopkMask.Text

/-! # The mask and the state after each call

Selection ranks the 32-bit keys. The final comparison is FP32 with flush to
zero, and keeps *all* ties. No floating-point precondition is imposed. -/

namespace Lachesis.TopkMask
open Front

/-- FlashInfer's float order (topk_common.cuh). -/
def key (x : Nat) : Nat :=
  if x < 2 ^ 31 then x + 2 ^ 31 else 2 ^ 32 - 1 - x

/-- A word of the row with fewer than k keys strictly above it and at
least k at or above it. The counts include every occurrence. -/
def Kth (size : Nat) (x : Nat → Nat) (n p : Nat) : Prop :=
  (∃ i < size, x i = p) ∧
  ((List.range size).filter fun i => key p < key (x i)).length < n ∧
  n ≤ ((List.range size).filter fun i => key p ≤ key (x i)).length

/-- Keep the original bits on an ordered greater-or-equal comparison.
A NaN on either side makes the result minus infinity. -/
def mask (x p : Nat) : Nat :=
  match (Float.f32.ex true x).cmp (Float.f32.ex true p) with
  | some .gt | some .eq => x
  | _ => 0xff800000

section
variable {Th Cta Clu E : Type} [Inhabited Cta] {host : HostProgram Clu (Option Nat × Loc)}
  (X : Exec (ids Th Cta Clu (Option Nat × Loc) host) E)

/-- Which launch wrote this byte, using the shared memory identity of
the allocation across the calls (Launches.host). -/
def Store (j : Nat) (e : E) (l : Option Nat × Loc) : Prop :=
  X.Writes e ∧ X.In e l ∧ ∃ t, X.thOf e = some t ∧ X.launchOf t = j

/-- Launch j writes the whole word. Every byte has a writer, and every
writer of that byte puts the indicated value there. -/
def Output (j off v : Nat) : Prop := ∀ b < 4,
  let l := (none, Loc.heap (memory j 3) (off + b))
  (∃ e, Store X j e l) ∧ ∀ e, Store X j e l → ∀ i, (X.fp e)[i]? = some l →
    (X.wv e).part 8 i = some (bits v (8 * b) 8)

/-- At each byte of the full MiB, the last write of this call is zero,
or the call leaves the byte alone. The host supplies zeros only once. -/
def Ready (j : Nat) : Prop := ∀ b < 2 ^ 20,
  let l := (none, Loc.heap 0 b)
  (¬∃ e, Store X j e l) ∨ ∃ e, Store X j e l ∧
    (∀ w, Store X j w l → w = e ∨ X.co w e) ∧
    ∀ i, (X.fp e)[i]? = some l → (X.wv e).part 8 i = some 0

/-- Every global store goes to this call's output or the cached state. -/
def Confined (S : Launches) : Prop := ∀ e l, X.Writes e → ¬X.IsInit e → X.In e l →
  X.space l = .global → ∃ j g, S.launches[j]? = some g ∧ Store X j e l ∧
    ((∃ b < 4 * rows g.ℓ * vocab g.ℓ, l = (none, .heap (memory j 3) b)) ∨
     (∃ b < 2 ^ 20, l = (none, .heap 0 b)))

def offset (ℓ : KLaunch) (r i : Nat) : Nat := 4 * (vocab ℓ * r + i)

def logit (ℓ : KLaunch) (r i : Nat) : Nat := ℓ.word (ℓ.arg 0 + offset ℓ r i)

/-- All the row's logits, including masked ones, have specified bits.
The host uses k = vocabulary size for a row with the filter disabled. -/
def Row (j : Nat) (ℓ : KLaunch) (r : Nat) : Prop :=
  let x := logit ℓ r
  if k ℓ r = vocab ℓ then ∀ i < vocab ℓ, Output X j (offset ℓ r i) (x i)
  else ∃ p, Kth (vocab ℓ) x (k ℓ r) p ∧ ∀ i < vocab ℓ, Output X j (offset ℓ r i) (mask (x i) p)

/-- **Corollary for a row without NaNs.** x is kept exactly if x ≥ the
k-th largest, equivalently if fewer than k entries are strictly greater.
Compare with flush to zero, counting equal entries separately. Keeping
means selecting the original bits. For x = −∞ the two outputs coincide. -/
def Row.noNaN (j : Nat) (ℓ : KLaunch) (r : Nat) : Prop :=
  let x := logit ℓ r
  let value := fun i => Float.f32.ex true (x i)
  (∀ i < vocab ℓ, (Float.f32.model (x i)).isNaN = false) →
    ∀ i < vocab ℓ,
      let greater := (List.range (vocab ℓ)).filter fun h => (value h).cmp (value i) == some .gt
      Output X j (offset ℓ r i) (if greater.length < k ℓ r then x i else 0xff800000)

end

/-- **What every call computes.** Confinement also covers runs stopped
part way. In every complete execution each call leaves the state ready
for another, including when the next batch has a different size or vocabulary. -/
def Results : Prop := ∀ ds, [text].mapM (decodeKernelText · (dependent := true)) = .ok ds →
  ∀ S : Launches, Contract S ds → S.Admits ds →
  ∀ runs, S.prog.Issued runs → ∀ (E : Type) (X : Exec _ E), S.prog.Executes runs X → X.Admitted →
    Confined X S ∧ (S.prog.Complete runs → ∀ j g, S.launches[j]? = some g →
      Ready X j ∧ ∀ r < rows g.ℓ, Row X j g.ℓ r ∧ Row.noNaN X j g.ℓ r)

end Lachesis.TopkMask
