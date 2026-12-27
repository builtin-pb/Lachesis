import Kernels.SparseAttention.ShieldLetters
import Kernels.SparseAttention.Performed
import Kernels.SparseAttention.PrologueInit

/-! # The scheduler's contract with the common prologue

No activation of an idle CTA is required. A single event in the body
suffices to establish both initializations for its CTA. -/

namespace Lachesis.SparseAttention.CLC
open Front Shield

variable {k : KLaunch} {d : KDecoded}

def offset : Bool → Nat | false => 229624 | true => 229632
def count : Bool → MbCount | false => ⟨1,by decide⟩ | true => ⟨330,by decide⟩

def initRec (c : Nat) (b : Bool) : Rec :=
  ⟨[[.acc ⟨mb c (offset b), .fresh (count b)⟩]],[]⟩

def Untouched (r : Rec) : Prop :=
  (∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → ∀ c p, sm c p ∈ a.fp → ¬Protected p) ∧
    (∀ u ∈ r.unit, ∀ a ∈ u, ∀ c p, sm c p ∈ a.fp → ¬Protected p)

/-- Facts at the cut just after the CTA barrier. -/
structure Started (H : History k d) (start : Thread k → Nat) : Prop where
  post : ∀ {t i r}, H.Past t i → start t ≤ i → (H.runs t)[i]? = some r →
    Letters t 0 0 (((H.runs t).take (i+1)).drop (start t))
  pre : ∀ {t i r}, H.Past t i → i < start t → (H.runs t)[i]? = some r →
    r.NoCancel ∧ (Untouched r ∨ ∃ b, r = initRec t.1 b)
  one : ∀ {t u : Thread k} {i j b}, t.1 = u.1 → H.Past t i → H.Past u j → i < start t → j < start u →
    (H.runs t)[i]? = some (initRec t.1 b) → (H.runs u)[j]? = some (initRec u.1 b) →
    t = u ∧ i = j
  path : ∀ {t i p x e}, start t ≤ i → H.X.ev e = .own t (t,i) p x →
    H.X.tcgen05 e = false → ∀ b, ∃ (u : Thread k) (j : Nat) (z : H.E), u.1 = t.1 ∧ j < start u ∧
      (H.runs u)[j]? = some (initRec u.1 b) ∧
      H.X.ev z = .own u (u,j) 0 (.acc ⟨mb u.1 (offset b), .fresh (count b)⟩) ∧
      H.X.BasePath z e

end Lachesis.SparseAttention.CLC
