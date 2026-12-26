import Kernels.TopkMask.RadixAtoms

/-! # Recycling one of the three global histograms

For one bin in one group, number each row's four possible digits even
when it takes the copy path. A slot cleared at K550 or K252 is named by
the digit that can next use it. A read is published by the following
meeting. In particular a read of the last digit is before K583 and hence
before the leader's fence even when the next row is a copy.

The meeting labels below are for order alone. A copy has the first
meeting only. The counter is incremented only at actual meetings. -/

namespace Lachesis.TopkMask.Radix
open Exec

variable {I : Ids} {E : Type} {G : Exec I E}

/-- A release reaches every covering acquire by synchronization, or
in the reset winner's own thread by program order. -/
structure Schedule (G : Exec I E) where
  address : Option Nat
  release : Nat → E → Prop
  acquire : Nat → E → Prop
  chain : ∀ i j x y, i ≤ j → release i x → acquire j y →
    G.CausalPo x y ∨ G.Sync x y ∧ ¬G.IsRestrictedFence x ∧ ¬G.IsRestrictedFence y

namespace Schedule

/-- The first meeting of row i is numbered 5i. For a digit n = 4i+d
the preceding meeting is 5i+d and the digit publishes at 5i+d+1. -/
def prior (n : Nat) := n + n / 4

/-- K550 clearing for digit k follows the preceding digit's initial
meeting. K252 instead follows the copy's only meeting. -/
def priorClear (ordinary : Nat → Bool) (k : Nat) :=
  if ordinary ((k-1)/4) then prior (k-1) else 5 * ((k-1)/4)

theorem prior_digit {i d : Nat} (hd : d < 4) : prior (4*i+d) = 5*i+d := by
  unfold prior
  omega

theorem prior_clear_le (ordinary : Nat → Bool) (k : Nat) : priorClear ordinary k ≤ prior k := by
  unfold priorClear prior
  split <;> omega

/-- A later clear of the same slot follows a meeting publishing the
read, even if a copy intervenes. For a copy clear, n cannot be in the
row doing that clear since it has no digits. -/
theorem gap {ordinary : Nat → Bool} {n k : Nat} (act : ordinary (n/4))
    (lt : n < k) (slot : k % 3 = n % 3) : prior n + 2 ≤ priorClear ordinary k := by
  unfold priorClear prior
  split
  · omega
  · rename_i copy
    have ne : n/4 ≠ (k-1)/4 := fun e => copy (e ▸ act)
    omega

variable (T : Schedule G)

/-- An access joined by a leader's release no later than meeting i. -/
def Published (i : Nat) (x : E) : Prop :=
  G.proxy x = .generic ∧ G.address x = T.address ∧
  ∃ k ≤ i, ∃ f, T.release k f ∧ G.BasePath x f

/-- An access after a leader's acquire at or beyond meeting i. -/
def Acquired (i : Nat) (y : E) : Prop :=
  G.proxy y = .generic ∧ G.address y = T.address ∧
  ∃ k ≥ i, ∃ a, T.acquire k a ∧ G.BasePath a y

theorem cross (h : G.Admitted) {i j : Nat} {x y : E}
    (hx : T.Published i x) (hy : T.Acquired j y) (le : i ≤ j) : G.Cause x y := by
  obtain ⟨px, ax, m, hm, f, hf, xf⟩ := hx
  obtain ⟨py, ay, n, hn, a, ha, ay'⟩ := hy
  have order := T.chain m n f a (hm.trans (le.trans hn)) hf ha
  have fa : G.BasePath f a := order.elim CausalPo.base (fun e => e.1.base e.2.1 e.2.2)
  exact h.base_cause ((xf.trans fa).trans ay') px py (ax.trans ay.symm)

end Schedule
end Lachesis.TopkMask.Radix
