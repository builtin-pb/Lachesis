import Kernels.TopkMask.RadixRing
import Kernels.TopkMask.RadixTurn
import Kernels.TopkMask.RangeHandoff
import Kernels.TopkMask.LaneBins

/-! # The schedule used by one global bin

An add or a load can be the last action in a prefix. It need only
have been published if somebody has already passed the corresponding
meeting. This is also enough to recover the clearing store preceding
each actual read of a recycled slot. -/

namespace Lachesis.TopkMask.Radix
open Front Schedule
set_option Elab.async false

variable {S : Launches} {H : History S}

def Schedule.Reached {I : Ids} {E : Type} {G : Exec I E} (D : Schedule G) (q : Nat) : Prop :=
  ∃ k ≥ q, ∃ a, D.acquire k a

/-- A copy row has both barriers after its leader's release. When
the cleared digit belongs to such a row, publication may wait for
the following row's first meeting, or the exit. -/
def Schedule.clearBy (ord : Nat → Bool) (N n : Nat) :=
  if n%4 = 0 ∧ n/4 < N ∧ ¬ord (n/4) then prior n + 5 else prior n

structure BinLane (κ : Fin S.launches.length) (g u : Nat) (t : S.Thread) : Prop where
  launch : t.1 = κ
  group : t.2.1.val / 3 = g
  lane : t.2.2.val = u

/-- The digit index names the next use of this slot. A copy clears
the slot of the next row's first digit. -/
inductive Clear (T : ∀ t, H.Trace t) (κ : Fin S.launches.length) (g u s : Nat) :
    Nat → H.E → Prop
  | digit {t : S.Thread} {i d e} {r : Row (T t) i} (lane : BinLane κ g u t)
      (lead : t.2.1.val % 3 = 0) (slot : s = (4*i+d+1)%3)
      (step : r.At d 2 452 e (.acc ⟨stateWord t (4*u+1024*s),.write .weak 0⟩)) :
      Clear T κ g u s (4*i+d+1) e
  | copy {t : S.Thread} {i e} {r : Copy.Row (T t) i} (lane : BinLane κ g u t)
      (lead : t.2.1.val % 3 = 0) (slot : s = (4*i+4)%3)
      (step : r.HandoffAt 194 e (.acc ⟨stateWord t (4*u+1024*s),.write .weak 0⟩)) :
      Clear T κ g u s (4*i+4) e

/-- N counts rows of this group. The final release and acquire have
label 5*N even though the register counts only real meetings. -/
structure Timeline (T : ∀ t, H.Trace t) (F : ∀ t, (T t).Finish) (κ : Fin S.launches.length)
    (g u s N : Nat) (D : Schedule H.X) : Prop where
  lane : u < 256
  slot : s < 3
  total : ∀ t : S.Thread, t.1 = κ → t.2.1.val/3 = g → (T t).seq.count = N
  add : ∀ {t i d e x} {r : Row (T t) i}, BinLane κ g u t → s = (4*i+d)%3 →
    r.At d 2 442 e x →
    D.Acquired (prior (4*i+d)) e ∧
    (D.Reached (prior (4*i+d)+1) → D.Published (prior (4*i+d)+1) e)
  load : ∀ {t i d e x} {r : Row (T t) i}, BinLane κ g u t → s = (4*i+d)%3 →
    r.At d 5 466 e x →
    D.Acquired (prior (4*i+d)+1) e ∧
    (D.Reached (prior (4*i+d)+2) → D.Published (prior (4*i+d)+2) e)
  clear : ∀ {n e}, Clear T κ g u s n e →
    D.Acquired (priorClear (Sites.ordinary S.launches[κ].ℓ g) n) e ∧
    (D.Reached (clearBy (Sites.ordinary S.launches[κ].ℓ g) N n) →
      D.Published (clearBy (Sites.ordinary S.launches[κ].ℓ g) N n) e)
  cleared : ∀ {n}, 0 < n → n/4 < N → Sites.ordinary S.launches[κ].ℓ g (n/4) →
    s = n%3 → D.Reached (prior n+1) → ∃ e, Clear T κ g u s n e
  reset : ∀ {t e}, H.Cleared κ g T F s u t e → D.Acquired (5*N) e
  unique : ∀ {t t' e f}, H.Cleared κ g T F s u t e → H.Cleared κ g T F s u t' f → e = f

end Lachesis.TopkMask.Radix
