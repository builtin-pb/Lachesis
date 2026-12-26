import Kernels.TopkMask.RangeRows
import Kernels.TopkMask.RangeStore

/-! # All vector passes

The copy, key staging and final masking loops share the same sequence
of global addresses. They perform an initial singleton exactly when
the number of visits is odd, then run their pair bodies to completion. -/

namespace Lachesis.TopkMask.VectorPass
open Front Flow

variable {S : Launches} {N n r j a : Nat} {t : S.Thread}

def count (t : S.Thread) :=
  visits 4 (span S.launches[t.1].ℓ (t.2.1.val % 3)) t.2.2.val

def atByte (t : S.Thread) (r j : Nat) :=
  4 * (r * vocab S.launches[t.1].ℓ + t.2.1.val % 3 * chunk S.launches[t.1].ℓ +
    cursor 4 t.2.2.val j)

def words (t : S.Thread) (r j a : Nat) : List (List (Option Nat × Loc)) :=
  (List.range 4).map fun e =>
    (List.range 4).map fun b => (some t.1.val, .heap (2 + a) (atByte t r j + e * 4 + b))

def loaded (y : Told) (p : Pick) :=
  (List.range 4).map fun j => (y.own j).loaded 4 (p.num j)

def tag (single first second N j : Nat) :=
  if j < N % 2 then single else if j % 2 = N % 2 then first else second

def test (t : S.Thread) :=
  let u := t.2.2.val
  let L := span S.launches[t.1].ℓ (t.2.1.val % 3)
  AluOp.apply (.setp .ne 32 true) [(L - 1 - 4 * u) &&& 4096, 0]

theorem odd (t : S.Thread) : test t = 0 ↔ count t % 2 = 1 := by
  let x := span S.launches[t.1].ℓ (t.2.1.val % 3) - 1 - 4 * t.2.2.val
  have h : x &&& 4096 = 0 ↔ count t % 2 = 1 :=
    singleton_test (w := 4) (.inr rfl) _ _
  rw [← h]
  have lt : x &&& 4096 < 2^31 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  change AluOp.apply (.setp .ne 32 true) [x &&& 4096, 0] = 0 ↔ _
  simp [AluOp.apply, Cmp.on, Cmp.test, toInt_small lt, toInt_small (by decide : 0 < 2^31)]

theorem tag_single {s f l : Nat} (h : N % 2 = 1) : tag s f l N 0 = s :=
  ite_eq_left (by omega)

theorem tag_first {s f l : Nat} (h : j % 2 = N % 2) : tag s f l N j = f := by
  unfold tag
  rw [ite_eq_right (by omega), ite_eq_left h]

theorem tag_second {s f l : Nat} (h : j % 2 = N % 2) : tag s f l N (j + 1) = l := by
  unfold tag
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Go backwards by pairs from the loop exit. No instruction count
depends on whether the back edge branches or falls through. -/
theorem pairs {cost : Nat} {P : Nat → Nat → Prop} (done : P N n)
    (step : ∀ j m, j + 1 < N → j % 2 = N % 2 → P (j + 2) m → P j (m + cost)) :
    P (N % 2) (n + cost * (N / 2)) := by
  suffices ∀ k ≤ N / 2, P (N - 2 * k) (n + cost * k) from
    (show N - 2 * (N / 2) = N % 2 by omega) ▸ this (N / 2) (by omega)
  intro k hk
  induction k with
  | zero => simpa using done
  | succ k ih =>
    rw [Nat.mul_succ cost, ← Nat.add_assoc]
    refine step _ _ (by omega) (by omega) ?_
    rw [show N - 2 * (k+1) + 2 = N - 2 * k by omega]
    exact ih (by omega)

theorem atByte_next : atByte t r (j+1) = atByte t r j + 16384 := by
  unfold atByte
  rw [cursor_next]
  omega

theorem element (t : S.Thread) (r j e : Nat) :
    atByte t r j + e * 4 = offset S.launches[t.1].ℓ r
      (t.2.1.val % 3 * chunk S.launches[t.1].ℓ + cursor 4 t.2.2.val j + e) :=
  (vector_offset ..).symm

variable (H : History S)
include H

theorem bounds (t : S.Thread) : 9 ≤ count t ∧ count t ≤ 15 := by
  obtain ⟨_, hc⟩ := H.call t.1
  obtain ⟨lo, hi, _⟩ := hc.span_bounds (Nat.mod_lt t.2.1.val (by decide : 0 < 3))
  exact visits_vector ⟨lo, hi⟩ (H.tid t)

theorem cursor_test (t : S.Thread) (j : Nat) :
    cursor 4 t.2.2.val j < span S.launches[t.1].ℓ (t.2.1.val % 3) ↔ j < count t := by
  obtain ⟨_, hc⟩ := H.call t.1
  exact cursor_lt (.inr rfl) (hc.span_bounds (Nat.mod_lt _ (by decide))).1 (H.tid t)

theorem cursor_bound (hj : j < count t) : cursor 4 t.2.2.val j < 57588 := by
  obtain ⟨_, hc⟩ := H.call t.1
  exact ((cursor_test H t j).mpr hj).trans_le (hc.span_bounds (Nat.mod_lt _ (by decide))).2.1

theorem byte_bound (hr : r < rows S.launches[t.1].ℓ) (hj : j < count t) :
    atByte t r j < 2 ^ 32 := by
  obtain ⟨_, hc⟩ := H.call t.1
  exact (hc.vector_bounds hr (Nat.mod_lt t.2.1.val (by decide)) (H.tid t) hj).2.2.2.2

theorem elems (hr : r < rows S.launches[t.1].ℓ) (hj : j < count t) (ha : a < 2) :
    S.launches[t.1].ℓ.arg a + atByte t r j + 16 < 2 ^ 64 ∧
    (S.prog.env t).elems (.sp .global) 4 4 (S.launches[t.1].ℓ.arg a + atByte t r j) =
      some (words t r j a) := by
  obtain ⟨_, hc⟩ := H.call t.1
  exact hc.vector_elems H.accepts t.2 hr (Nat.mod_lt t.2.1.val (by decide)) (H.tid t) hj a ha

theorem back (hj : j < count t) :
    AluOp.apply (.setp .lt 32 false)
      [cursor 4 t.2.2.val (j+2), span S.launches[t.1].ℓ (t.2.1.val % 3)] =
    ind (j + 2 < count t) := by
  obtain ⟨_, hc⟩ := H.call t.1
  have hi := (hc.span_bounds (Nat.mod_lt t.2.1.val (by decide : 0 < 3))).2.1
  have hb := cursor_bound H hj
  rw [a_ltu, Nat.mod_eq_of_lt (by rw [cursor_pair]; omega), Nat.mod_eq_of_lt (by omega)]
  simp only [cursor_test H]

end Lachesis.TopkMask.VectorPass
#print axioms Lachesis.TopkMask.VectorPass.pairs
#print axioms Lachesis.TopkMask.VectorPass.elems
