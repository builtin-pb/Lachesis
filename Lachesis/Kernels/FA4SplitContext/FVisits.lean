import Kernels.FA4SplitContext.W15Seen
import Kernels.FA4SplitContext.PrepareLocal

/-! # Visits to the scheduler mailbox by a consuming lane

Number a visit by the earlier returns of this lane. A returned wait
leaves the lane in phase one, and the intervening instruction takes it
to phase two. Nothing about the producer, data or progress enters here.
-/

namespace Lachesis.FA4SplitContext.Tile.Visit
open Front Exec W15
open Dispatch (Record Location)
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j h k : Nat} {e w : H.E} {b d : Bool}

open scoped Classical in
noncomputable def ord (H : History c S p f a) (t : S.Thread) : Nat → Nat
  | 0 => 0
  | i+1 => if ∃ e, Giving H t i e then ord H t i + 1 else ord H t i

structure Prior (H : History c S p f a) (t : S.Thread) (i h : Nat) : Prop where
  heard : 0 < h → ∃ j, j+h ≤ i ∧ ∃ b w, Hearing H t j b w ∧ ord H t j = ord H t i
  fresh : ∀ j < i, ∀ b w, Hearing H t j b w → ord H t j < ord H t i ∨ 0 < h
  earlier : ∀ n, ord H t i = n+1 → ∃ j < i, ∃ b w, Hearing H t j b w ∧ ord H t j = n
  returned : ∀ j < i, ∀ w, Giving H t j w → ord H t j < ord H t i

theorem Prior.zero : Prior H t 0 0 := by
  constructor <;> simp [ord]

theorem skip (no : ¬∃ e, Giving H t i e) : ord H t (i+1) = ord H t i := by
  rw [ord,if_neg no]

theorem next (yes : ∃ e, Giving H t i e) : ord H t (i+1) = ord H t i + 1 := by
  rw [ord,if_pos yes]

theorem Prior.silent (p : Prior H t i h) (none : ∀ b w, ¬ Hearing H t i b w)
    (no : ¬∃ e, Giving H t i e)
    (advance : (h = 0 ∧ k = 0) ∨ (0 < h ∧ 0 < k ∧ k ≤ h+1)) :
    Prior H t (i+1) k := by
  constructor
  · intro pos
    obtain ⟨j,hj,b,w,hear,count⟩ := p.heard (by omega)
    exact ⟨j,by omega,b,w,hear,count.trans (skip no).symm⟩
  · intro j lt b w hear
    rw [skip no]
    rcases Nat.lt_succ_iff.mp lt |>.eq_or_lt with rfl|lt
    · exact (none _ _ hear).elim
    exact (p.fresh _ lt _ _ hear).imp_right (by omega)
  · intro n eq
    rw [skip no] at eq
    obtain ⟨j,lt,rest⟩ := p.earlier n eq
    exact ⟨j,by omega,rest⟩
  · intro j lt w give
    rw [skip no]
    rcases Nat.lt_succ_iff.mp lt |>.eq_or_lt with rfl|lt
    · exact (no ⟨_,give⟩).elim
    exact p.returned _ lt _ give

theorem mono (H : History c S p f a) (t : S.Thread) : Monotone (ord H t) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [ord]
  split <;> omega

theorem Prior.take (p : Prior H t i 0) (yes : ∃ b w, Hearing H t i b w)
    (no : ¬∃ e, Giving H t i e) : Prior H t (i+1) 1 := by
  constructor
  · obtain ⟨b,w,hit⟩ := yes
    exact fun _ => ⟨i,le_rfl,b,w,hit,(skip no).symm⟩
  · exact fun _ _ _ _ _ => .inr (by decide)
  · intro n eq
    rw [skip no] at eq
    obtain ⟨j,lt,rest⟩ := p.earlier n eq
    exact ⟨j,by omega,rest⟩
  · intro j lt w give
    rw [skip no]
    rcases Nat.lt_succ_iff.mp lt |>.eq_or_lt with rfl|lt
    · exact (no ⟨_,give⟩).elim
    exact p.returned _ lt _ give

theorem Prior.give (p : Prior H t i 2) (yes : ∃ e, Giving H t i e) :
    Prior H t (i+1) 0 := by
  have lt (j) (h : j < i+1) : ord H t j < ord H t (i+1) := by
    rw [next yes]
    exact Nat.lt_succ_of_le (mono H t (Nat.lt_succ_iff.mp h))
  constructor
  · intro h; omega
  · exact fun j h _ _ _ => .inl (lt _ h)
  · intro n eq
    rw [next yes,Nat.succ.injEq] at eq
    obtain ⟨j,hj,b,w,hit,count⟩ := p.heard (by decide)
    exact ⟨j,by omega,b,w,hit,count.trans eq⟩
  exact fun j h _ _ => lt _ h

end Lachesis.FA4SplitContext.Tile.Visit
