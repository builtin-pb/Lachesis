import Kernels.TopkMask.RadixTimeline

/-! # Ordering the successive uses of one global bin

Digit n has positions 3*n for the clearing store, 3*n+1 for all
contributions and 3*n+2 for all loads. A clear for the next row
may be the last actual store before reset. The triples give an
order even when a copy has skipped entire digit searches. -/

namespace Lachesis.TopkMask.Radix
open Schedule
set_option Elab.async false

variable {I : Ids} {E : Type} {G : Exec I E} {D : Schedule G}
  {ord : Nat → Bool} {s N n m p q r t : Nat} {e f : E}

theorem Schedule.Acquired.reached (h : D.Acquired m e) (le : n ≤ m) : D.Reached n := by
  obtain ⟨_,_,k,hk,a,ha,_⟩ := h
  exact ⟨k,le.trans hk,a,ha⟩

inductive Period (ord : Nat → Bool) (s N : Nat) : Nat → Nat → Nat → Prop
  | clear {k} (pos : 0 < k) (bound : k ≤ 4*N) (slot : s = k%3)
      (origin : ord ((k-1)/4) ∨ k%4 = 0) :
      Period ord s N (3*k) (priorClear ord k) (clearBy ord N k)
  | digit {k j} (active : ord (k/4)) (bound : k < 4*N) (slot : s = k%3) (hj : j < 2) :
      Period ord s N (3*k+1+j) (prior k+j) (prior k+j+1)
  | reset : Period ord s N (12*N+1) (5*N) (5*N+1)

theorem Period.limit (h : Period ord s N n p q) : n ≤ 12*N+1 := by
  cases h <;> omega

/-- A copy does not use the slot prepared for its digit zero.
It clears only the next row's slot, which is different. Thus even
the delayed publication precedes any later clear of the same slot. -/
private theorem clear_gap {a b : Nat} (origin : ord ((a-1)/4) ∨ a%4 = 0)
    (next : ord ((b-1)/4) ∨ b%4 = 0) (lt : a < b) (eq : a%3 = b%3) :
    clearBy ord N a ≤ priorClear ord b := by
  unfold clearBy priorClear prior
  split
  · rename_i delayed
    split
    · rename_i act
      have ne : (b-1)/4 ≠ a/4 := fun e => delayed.2.2 (e ▸ act)
      omega
    · rename_i copy
      have := next.resolve_left copy
      omega
  · split
    · omega
    · rename_i copy
      rcases origin with h|h
      · have ne : (a-1)/4 ≠ (b-1)/4 := fun e => copy (e ▸ h)
        omega
      · omega

theorem Period.order (h : Period ord s N n p q) (g : Period ord s N m r t) (lt : n < m) :
    q ≤ r := by
  cases h with
  | reset => have := g.limit; omega
  | @clear a _ _ ha origin =>
    cases g with
    | clear _ _ hb next => exact clear_gap origin next (by omega) (ha.symm.trans hb)
    | @digit b _ active _ _ _ =>
      unfold clearBy prior
      split
      · rename_i delayed
        have ne : b/4 ≠ a/4 := fun e => delayed.2.2 (e ▸ active)
        omega
      · omega
    | reset => unfold clearBy prior; split <;> omega
  | @digit a j active _ hs _ =>
    cases g with
    | @clear b _ _ slot _ =>
      have sep := gap (k := b) active (by omega) (slot.symm.trans hs)
      omega
    | @digit b _ _ _ slot _ =>
      by_cases eq : a = b
      · subst b; omega
      · have sep := (gap (k := b) active (by omega) (slot.symm.trans hs)).trans
          (prior_clear_le _ _)
        omega
    | reset => unfold prior; omega

def Ranked (D : Schedule G) (ord : Nat → Bool) (s N : Nat) (e : E) (n : Nat) : Prop :=
  ∃ p q, Period ord s N n p q ∧ D.Acquired p e ∧
    (n < 12*N+1 → D.Reached q → D.Published q e)

theorem Ranked.before (h : Ranked D ord s N e n) (g : Ranked D ord s N f m)
    (ok : G.Admitted) (lt : n < m) : G.Cause e f := by
  obtain ⟨_,_,x,hx,pub⟩ := h
  obtain ⟨_,_,y,hy,_⟩ := g
  have le := x.order y lt
  exact D.cross ok (pub (lt.trans_le y.limit) (hy.reached le)) hy le

end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.Ranked.before
