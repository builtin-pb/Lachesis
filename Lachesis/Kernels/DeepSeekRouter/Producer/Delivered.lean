import Kernels.DeepSeekRouter.Election
import Kernels.DeepSeekRouter.Kinds

/-! # Interface between the two routing launches -/

namespace Lachesis.Router
open Front

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}

/-- The producer saw the original bytes of the two score inputs. -/
def History.Fresh (H : History g S A B) : Prop :=
  ∀ {w e : H.E} {t : S.Thread} {i k : Nat} {x : Arr} {o n : Nat} {v : Val} {l},
    t.1.val = 0 → (x = .bias ∨ x = .logits) → o+n ≤ x.bytes g A.ℓ →
    H.X.ev e = .own t (t,i) k (.acc ⟨arrayBytes (S:=S) A.ℓ t x o n,.read .weak .ret v⟩) →
    H.X.rf w l e → H.X.IsInit w

namespace Producer.Election

variable {P : Tracks H} (E : Election P)

/-- A load after the CTA barrier sees the value posted before it. -/
def SharedRead : Prop :=
  ∀ {t u : S.Thread} (ht : t.1.val = 0) (hu : u.1.val = 0)
    {i j n v : Nat} {w : Val} {e f : H.E},
    row t = row u → Publish (E.laneTrace t ht) i n v → (E.laneTrace u hu).meetAt 6 < j →
    H.X.ev e = .own t (t,i) 0 (.acc ⟨sharedWord (S:=S) t n,.write .weak v⟩) →
    H.X.ev f = .own u (u,j) 0 (.acc ⟨sharedWord (S:=S) u n,.read .weak .ret w⟩) →
    v < 2^32 → w = .num v

def Wrote (x : Arr) (o n v : Nat) : Prop :=
  ∃ (t : S.Thread) (ht : t.1.val = 0) (i : Nat) (e : H.E), Emission (E.laneTrace t ht) i x o n v ∧
    H.X.ev e = .own t (t,i) 0 (.acc ⟨arrayBytes (S:=S) A.ℓ t x o n,.write .weak v⟩)

structure Delivered (expert weight : Nat → Nat) : Prop where
  selected : ∀ t < rows A.ℓ, Regular g A.ℓ t →
    Chosen g A.ℓ t (fun j => expert (8*t+j)) (fun j => weight (8*t+j))
  ids : ∀ t < rows A.ℓ, (∀ j < 8, expert (8*t+j) < 256) ∨ (∀ j < 8, expert (8*t+j) = 256)
  records : ∀ i < 8 * rows A.ℓ, weight i < 65536 ∧
    E.Wrote .packed (4*i) 2 (weight i) ∧ E.Wrote .packed (4*i+2) 2 (expert i) ∧
    E.Wrote .weight (2*i) 2 (weight i)
  scratch : ∀ i < 512, E.Wrote .scratch (4*i) 4 0

end Producer.Election
end Lachesis.Router
