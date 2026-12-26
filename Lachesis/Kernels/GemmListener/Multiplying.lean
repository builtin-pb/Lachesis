import Kernels.GemmListener.MultJoin

/-! # The multiplying warp -/

namespace Lachesis.GemmListener
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {q : St}

theorem mul_squares0 (h : Setup k d) (hr : rk k t.1 = 0) {V : Nat} (hV : Visits a V) : ∀ {i v y : Nat} {f : Bool}, v + (i + 1) = V →
    Go k d t a (70 + (100 + 104 * steps k) * (i + 1)) 822 (m0 0 + 3 + v * (5 * steps k + 1)) 2 { q with fl := f } (mHead0 k q.ptr v (v * steps k) y) (loop (multiplying k t.1 0) (i + 1) v ++ closing k t.1 0 V)
  | 0, v, y, f, hv => by
    have hm : more (a v) = false := by have := hV.2.2; rwa [← hv] at this
    rw [loop, loop, List.append_nil]
    refine (mul_square0 (n := 70) h hr fun f' => ?_).mono (by omega)
    rw [hm]; subst hv
    simp only [closing, hr, show ¬(0 : Nat) = 2 by decide, show ¬(0 : Nat) = 1 by decide, false_and, show (0 : Nat) % 2 = 0 by decide, Bool.false_eq_true, ite_true, ite_false]
    exact (mul_end0 (q := { q with fl := f' }) h hr).mono (by omega)
  | i + 1, v, y, f, hv => by
    have hm : more (a v) = true := hV.2.1 v (by omega)
    rw [loop, List.append_assoc]
    refine (mul_square0 (n := 70 + (100 + 104 * steps k) * (i + 1)) h hr fun f' => ?_).mono (by rw [Nat.mul_succ _ (i + 1)]; omega)
    rw [hm]
    exact mul_squares0 h hr hV (by omega)

theorem mul_squares1 (h : Setup k d) (hr : rk k t.1 = 1) {V : Nat} (hV : Visits a V) : ∀ {i v : Nat}, v + (i + 1) = V →
    Go k d t a (70 + 60 * (i + 1)) 822 (m0 0 + 3) 2 q (mHead1 k q.ptr v 0 0) (loop (multiplying k t.1 0) (i + 1) v ++ closing k t.1 0 V)
  | 0, v, hv => by
    have hm : more (a v) = false := by have := hV.2.2; rwa [← hv] at this
    rw [loop, loop, List.append_nil]
    refine (mul_square1 (n := 70) h hr ?_).mono (by omega)
    rw [hm]; subst hv
    simp only [closing, hr, show ¬(0 : Nat) = 2 by decide, show ¬(0 : Nat) = 1 by decide, false_and, show ¬(1 : Nat) % 2 = 0 by decide, Bool.false_eq_true, ite_true, ite_false]
    exact (mul_end1 h hr).mono (by omega)
  | i + 1, v, hv => by
    have hm : more (a v) = true := hV.2.1 v (by omega)
    rw [loop, List.append_assoc]
    refine (mul_square1 (n := 70 + 60 * (i + 1)) h hr ?_).mono (by omega)
    rw [hm]
    exact mul_squares1 h hr hV (by omega)

theorem mul_squares2 (h : Setup k d) (hr : rk k t.1 = 2) {V : Nat} (hV : Visits a V) : ∀ {i v y : Nat} {f : Bool}, v + (i + 1) = V →
    Go k d t a (70 + (100 + 104 * steps k) * (i + 1)) 822 (m0 0 + 3 + v * (5 * steps k + 1)) 2 { q with fl := f } (mHead2 k q.ptr v (v * steps k) y) (loop (multiplying k t.1 0) (i + 1) v ++ closing k t.1 0 V)
  | 0, v, y, f, hv => by
    have hm : more (a v) = false := by have := hV.2.2; rwa [← hv] at this
    rw [loop, loop, List.append_nil]
    refine (mul_square2 (n := 70) h hr fun f' => ?_).mono (by omega)
    rw [hm]; subst hv
    simp only [closing, hr, show ¬(0 : Nat) = 2 by decide, show ¬(0 : Nat) = 1 by decide, false_and, show (2 : Nat) % 2 = 0 by decide, Bool.false_eq_true, ite_true, ite_false]
    exact (mul_end2 (q := { q with fl := f' }) h hr).mono (by omega)
  | i + 1, v, y, f, hv => by
    have hm : more (a v) = true := hV.2.1 v (by omega)
    rw [loop, List.append_assoc]
    refine (mul_square2 (n := 70 + (100 + 104 * steps k) * (i + 1)) h hr fun f' => ?_).mono (by rw [Nat.mul_succ _ (i + 1)]; omega)
    rw [hm]
    exact mul_squares2 h hr hV (by omega)

theorem mul_squares3 (h : Setup k d) (hr : rk k t.1 = 3) {V : Nat} (hV : Visits a V) : ∀ {i v : Nat}, v + (i + 1) = V →
    Go k d t a (70 + 60 * (i + 1)) 822 (m0 0 + 3) 2 q (mHead3 k q.ptr v 0 0) (loop (multiplying k t.1 0) (i + 1) v ++ closing k t.1 0 V)
  | 0, v, hv => by
    have hm : more (a v) = false := by have := hV.2.2; rwa [← hv] at this
    rw [loop, loop, List.append_nil]
    refine (mul_square3 (n := 70) h hr ?_).mono (by omega)
    rw [hm]; subst hv
    simp only [closing, hr, show ¬(0 : Nat) = 2 by decide, show ¬(0 : Nat) = 1 by decide, false_and, show ¬(3 : Nat) % 2 = 0 by decide, Bool.false_eq_true, ite_true, ite_false]
    exact (mul_end3 h hr).mono (by omega)
  | i + 1, v, hv => by
    have hm : more (a v) = true := hV.2.1 v (by omega)
    rw [loop, List.append_assoc]
    refine (mul_square3 (n := 70 + 60 * (i + 1)) h hr ?_).mono (by omega)
    rw [hm]
    exact mul_squares3 h hr hV (by omega)

/-- **The warp that multiplies.** -/
theorem multiplying_walk (h : Setup k d) (hw : wp t = 0) : Role k d t := by
  intro V
  refine ⟨60 + (70 + (100 + 104 * steps k) * V), fun a hV f => ?_⟩
  obtain ⟨f', rfl⟩ : ∃ f', V = f' + 1 := ⟨V - 1, by have := hV.1; omega⟩
  have hrk := h.rk_lt t.1
  rw [hw]
  simp only [before, visit, show ¬(0 : Nat) = 2 by decide, show ¬(0 : Nat) = 1 by decide, show ¬4 ≤ (0 : Nat) by decide, false_and, ite_true, ite_false]
  obtain hr | hr | hr | hr : rk k t.1 = 0 ∨ rk k t.1 = 1 ∨ rk k t.1 = 2 ∨ rk k t.1 = 3 := by omega
  · have I := mul_in0 (a := a) (m := m0 0) (q := { fl := f }) h hr fun e => by
      have S := mul_squares0 (q := { ptr := e }) h hr hV (i := f') (v := 0) (y := 0) (f := f) (by omega)
      simp only [Nat.zero_mul, Nat.add_zero] at S
      exact S
    exact (Go.sel (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate]) I).mono (by omega)
  · have I := mul_in1 (a := a) (m := m0 0) (q := { fl := f }) h hr fun e => mul_squares1 (q := { fl := f, ptr := e }) h hr hV (i := f') (v := 0) (by omega)
    refine (Go.sel (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate]) I).mono ?_
    have : 60 * (f' + 1) ≤ (100 + 104 * steps k) * (f' + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  · have I := mul_in2 (a := a) (m := m0 0) (q := { fl := f }) h hr fun e => by
      have S := mul_squares2 (q := { ptr := e }) h hr hV (i := f') (v := 0) (y := 0) (f := f) (by omega)
      simp only [Nat.zero_mul, Nat.add_zero] at S
      exact S
    exact (Go.sel (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate]) I).mono (by omega)
  · have I := mul_in3 (a := a) (m := m0 0) (q := { fl := f }) h hr fun e => mul_squares3 (q := { fl := f, ptr := e }) h hr hV (i := f') (v := 0) (by omega)
    refine (Go.sel (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate]) I).mono ?_
    have : 60 * (f' + 1) ≤ (100 + 104 * steps k) * (f' + 1) := Nat.mul_le_mul_right _ (by omega)
    omega

end Lachesis.GemmListener
