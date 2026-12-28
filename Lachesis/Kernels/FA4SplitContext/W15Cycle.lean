import Kernels.FA4SplitContext.W15Setup

/-! # The mailbox protocol before learning the scheduler inputs

These obligations concern only a thread's own sequence of operations.
A returned full wait names a visit. Returning the slot in that visit
requires the earlier wait, with at least the intervening data load.
No progress or agreement between threads is assumed.
-/

namespace Lachesis.FA4SplitContext.W15
open Front Exec

variable {c : Call} {S : Launches} {p f a : Launched}

def Hearing (H : History c S p f a) (t : S.Thread) (i : Nat) (odd : Bool) (e : H.E) : Prop :=
  ∃ v, H.X.ev e = .own t (t,i) 1 (.acc ⟨Tile.shared t.2.1.val 2368 8,
    .read (.strong .acquire .cta) (.wait (.parity odd)) v⟩)

def Giving (H : History c S p f a) (t : S.Thread) (i : Nat) (e : H.E) : Prop :=
  ∃ v, H.X.ev e = .own t (t,i) 0 (.acc ⟨Tile.shared t.2.1.val 2376 8,
    .rmw (.strong (.relaxed,.release) .cta) (.mb 1 0) (some .ret) v⟩)

structure Consumer (H : History c S p f a) (t : S.Thread) (ord : Nat → Nat) : Prop where
  parity : ∀ {i odd q}, Hearing H t i odd q → odd = ((ord i + 1) % 2 == 0)
  earlier : ∀ {i odd q n}, Hearing H t i odd q → ord i = n+1 →
    ∃ j < i, ∃ b w, Hearing H t j b w ∧ ord j = n
  unique : ∀ {i j a b q w}, Hearing H t i a q → Hearing H t j b w → ord i = ord j → q = w
  wait : ∀ {i e}, Giving H t i e → ∃ j, j+1 < i ∧ ∃ b w, Hearing H t j b w ∧ ord j = ord i
  single : ∀ {i j e w}, Giving H t i e → Giving H t j w → ord i = ord j → e = w

def Consumers (H : History c S p f a) : Prop :=
  ∀ t : S.Thread, t.1.val = 1 → ∃ ord, Consumer H t ord

end Lachesis.FA4SplitContext.W15
