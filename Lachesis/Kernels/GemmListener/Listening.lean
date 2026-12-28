import Kernels.GemmListener.ListeningLines

/-! # The listening warp -/

namespace Lachesis.GemmListener
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m v : Nat} {q : St} {F : List Entry}

/-- The steps that are left of a square, `f + 1` of them, from the `j`-th on. -/
theorem hear_steps (h : Setup k d) (hr : rk k t.1 % 2 = 1) {g : Nat} (cont : Go k d t a n 1926 m 2 q (hearHead t v (g + steps k)) F) :
    ∀ {f j : Nat}, j + (f + 1) = steps k → Go k d t a (n + 27 * (f + 1)) 1899 m 2 q (hearStep t v g j) (loop (fun j => hear1 k t.1 v j (g + j) m) (f + 1) j ++ F)
  | 0, j, e => by
    rw [loop, loop, List.append_nil]
    exact hear_s1 h hr (by omega) cont
  | f + 1, j, e => by
    rw [loop, List.append_assoc]
    exact hear_s0 (n := n + 27 * (f + 1)) h hr (by omega) (hear_steps h hr cont (by omega))

theorem hear_squares (h : Setup k d) (hr : rk k t.1 % 2 = 1) {V : Nat} (hV : Visits a V) : ∀ {f v : Nat}, v + (f + 1) = V →
    Go k d t a (2 + (40 + 27 * steps k) * (f + 1)) 1896 (m0 3) 2 q (hearHead t v (v * steps k)) (loop (listening k t.1 3) (f + 1) v) := by
  have hz := h.sizes
  obtain ⟨s, hs⟩ : ∃ s, steps k = s + 1 := ⟨steps k - 1, by omega⟩
  have square {n v : Nat} {F : List Entry} (T : Go k d t a (n + 30) 1926 (m0 3) 2 q (hearHead t v (v * steps k + steps k)) (reading v (steps k + 1) (m0 3) ![1931, 1934, 1943, 1945, 1949] ++ F)) :
      Go k d t a (n + (40 + 27 * steps k)) 1896 (m0 3) 2 q (hearHead t v (v * steps k)) (listening k t.1 3 v ++ F) := by
    have := hear_steps (j := 0) (f := s) h hr T (by omega)
    rw [← hs] at this
    unfold listening
    rw [List.append_assoc]
    exact (hear_a h this).mono (by omega)
  intro f
  induction f with
  | zero =>
    intro v e
    have hm : ¬more (a v) = true := by have := hV.2.2; rw [← e] at this; simpa using this
    rw [loop, loop]
    exact (square (n := 2) (hear_c0 h hm (Go.exit (n := 0) h rfl rfl))).mono (by omega)
  | succ f ih =>
    intro v e
    have := ih (v := v + 1) (by omega)
    rw [show (v + 1) * steps k = v * steps k + steps k by ring] at this
    rw [loop]
    exact (square (hear_c1 h (hV.2.1 v (by omega)) this)).mono (by rw [Nat.mul_succ _ (f + 1)]; omega)

/-- **The warp that listens**: one lane, in a pair's second block. -/
theorem listening_walk (h : Setup k d) (hw : wp t = 3) : Role k d t := by
  intro V
  refine ⟨40 + (2 + (40 + 27 * steps k) * V), fun a hV f => ?_⟩
  rw [hw]
  simp only [before, visit, closing, show ¬(3 : Nat) = 0 by decide, show ¬(3 : Nat) = 1 by decide, show ¬(3 : Nat) = 2 by decide, show ¬4 ≤ (3 : Nat) by decide, false_and, true_and, ite_false, List.nil_append, List.append_nil]
  by_cases hl : rk k t.1 % 2 = 1 ∧ ln t = el t
  · rw [ite_eq_left hl]
    obtain ⟨f', rfl⟩ : ∃ f', V = f' + 1 := ⟨V - 1, by have := hV.1; omega⟩
    have S := hear_squares (q := { fl := f }) h hl.1 hV (f := f') (v := 0) (by omega)
    simp only [Nat.zero_mul] at S
    exact (Go.sel (by simp [Keeps, regsOpen, hw, hl, ind, List.lookup]) (hear_in h S)).mono (by omega)
  · rw [ite_eq_right hl, loop_none]
    exact (Go.sel (by simp [Keeps, regsOpen, hw, ind, List.lookup]) (hear_out h (by omega))).mono (by omega)

end Lachesis.GemmListener
