import Kernels.GemmListener.LoadingFill
import Kernels.GemmListener.LoadingRest

/-! # The loading warp: square after square -/

namespace Lachesis.GemmListener
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m x v : Nat} {q : St} {F : List Entry}

/-- The fillings that are left of a square's, `f + 1` of them, from the `j`-th on. -/
theorem fills (h : Setup k d) (hx : x = if ln t = el t then 0 else 1) {c G : Nat} (hG : G = v * steps k + steps k)
    (cont : ∀ q' : St, Go k d t a n 540 (m + steps k) 2 q' (lFull t a x v G c) F) :
    ∀ {f j : Nat} {q : St}, j + (f + 1) = steps k →
      (j < 8 → Go k d t a (n + 60 * (f + 1)) 437 (m + j) 2 q (lFill1 t a x v (v * steps k + j) j) (loop (fun j => load1 k t.1 (ln t) (el t) a v j (v * steps k + j) (m + j) (if j < 8 then 437 else 494)) (f + 1) j ++ F)) ∧
      (8 ≤ j → Go k d t a (n + 60 * (f + 1)) 494 (m + j) 2 q (lFill2 t a x v (v * steps k + j) j) (loop (fun j => load1 k t.1 (ln t) (el t) a v j (v * steps k + j) (m + j) (if j < 8 then 437 else 494)) (f + 1) j ++ F))
  | 0, j, q, hj => by
    have hm : m + steps k = m + j + 1 := by omega
    have hg : G = v * steps k + j + 1 := by omega
    subst hg; rw [hm] at cont
    refine ⟨fun h8 => ?_, fun h8 => ?_⟩
    · simp only [loop, List.append_nil, h8, ite_true]
      refine (fill1 (n := n + 16) h hx (by omega) slice_lt fun q' => ?_).mono (by omega)
      rw [ite_eq_left (by omega)]
      exact (load_out1 h (by omega) (by omega) (cont q')).mono (by omega)
    · simp only [loop, List.append_nil, show ¬j < 8 by omega, ite_false]
      refine (fill2 (n := n + 16) h hx (by omega) slice_lt fun q' => ?_).mono (by omega)
      rw [ite_eq_right (by omega)]
      exact (load_out2 h (by omega) (cont q')).mono (by omega)
  | f + 1, j, q, hj => by
    refine ⟨fun h8 => ?_, fun h8 => ?_⟩
    · rw [loop, List.append_assoc]; simp only [h8, ite_true]
      refine (fill1 (n := n + 60 * (f + 1) + 16) h hx (by omega) slice_lt fun q' => ?_).mono (by omega)
      have ih := fills h hx hG cont (f := f) (j := j + 1) (q := q') (by omega)
      by_cases h9 : j + 1 < 8
      · rw [ite_eq_right (by omega)]; exact (load_next1 h (by omega) (ih.1 h9)).mono (by omega)
      · obtain rfl : j = 7 := by omega
        rw [ite_eq_left (by omega)]; exact (load_on h (by omega) (by omega) (ih.2 (by omega))).mono (by omega)
    · rw [loop, List.append_assoc]; simp only [show ¬j < 8 by omega, ite_false]
      refine (fill2 (n := n + 60 * (f + 1) + 16) h hx (by omega) slice_lt fun q' => ?_).mono (by omega)
      rw [ite_eq_right (by omega)]; exact (load_next2 h (by omega) ((fills h hx hG cont (f := f) (j := j + 1) (q := q') (by omega)).2 (by omega))).mono (by omega)

/-- A square. -/
theorem load_square (h : Setup k d) (hx : x = if ln t = el t then 0 else 1) {c : Nat}
    (cont : ∀ q' : St, if more (a v) then Go k d t a n 403 (m0 2 + (v + 1) * (steps k + 1)) 2 q' (lHead t a x (v + 1) ((v + 1) * steps k) c) F
      else Go k d t a n 644 (m0 2 + (v + 1) * (steps k + 1)) 2 q' [(332, 1 - (v + 1) * steps k / 8 % 2), (336, (v + 1) * steps k % 8)] F) :
    Go k d t a (n + (100 + 60 * steps k)) 403 (m0 2 + v * (steps k + 1)) 2 q (lHead t a x v (v * steps k) c) (loading k t.1 2 (ln t) (el t) a v ++ F) := by
  have hz := h.sizes
  obtain ⟨f, hf⟩ : ∃ f, steps k = f + 1 := ⟨steps k - 1, by omega⟩
  have hG : (v + 1) * steps k = v * steps k + steps k := by ring
  rw [show m0 2 + (v + 1) * (steps k + 1) = m0 2 + v * (steps k + 1) + steps k + 1 by ring] at cont
  have last (q' : St) :=
    let c' := cont q'
    show Go k d t a (n + 60) 540 (m0 2 + v * (steps k + 1) + steps k) 2 q' (lFull t a x v ((v + 1) * steps k) c) _ from
    dite (turned k) (fun ht => dite (more (a v) = true) (fun hy => (load_read1 (S := steps k) h ht hy (by rw [ite_eq_left hy] at c'; exact c')).mono (by omega)) (fun hy => (load_last1 (S := steps k) h ht hy (by rw [ite_eq_right hy] at c'; exact c')).mono (by omega)))
      (fun ht => dite (more (a v) = true) (fun hy => (load_read0 (S := steps k) h ht hy (by rw [ite_eq_left hy] at c'; exact c')).mono (by omega)) (fun hy => (load_last0 (S := steps k) h ht hy (by rw [ite_eq_right hy] at c'; exact c')).mono (by omega)))
  have all := (fills (n := n + 60) (m := m0 2 + v * (steps k + 1)) (c := c) h hx hG last (f := f) (j := 0) (q := q) (by omega)).1 (by decide)
  rw [← hf] at all
  simp only [lFill1, Nat.add_zero, Nat.mul_zero] at all
  unfold loading
  simp only [reading, List.append_assoc, List.cons_append, List.nil_append]
  by_cases hr : rk k t.1 = 0
  · simp only [lHead, ite_eq_left hr, List.cons_append, List.nil_append] at all ⊢
    exact (load_head1 (n := n + 60 + 60 * steps k) (v := v) h hr all).mono (by omega)
  · simp only [lHead, ite_eq_right hr, List.nil_append] at all ⊢
    exact (load_head0 (n := n + 60 + 60 * steps k) (v := v) h hr all).mono (by omega)

theorem load_squares (h : Setup k d) (hx : x = if ln t = el t then 0 else 1) {V : Nat} (hV : Visits a V) : ∀ {f v : Nat} {q : St}, v + (f + 1) = V →
    Go k d t a (72 + (100 + 60 * steps k) * (f + 1)) 403 (m0 2 + v * (steps k + 1)) 2 q (lHead t a x v (v * steps k) 0) (loop (loading k t.1 2 (ln t) (el t) a) (f + 1) v ++ closing k t.1 2 V)
  | 0, v, q, e => by
    have hm : more (a v) = false := by have := hV.2.2; rwa [← e] at this
    rw [loop, loop, List.append_nil]
    refine (load_square (n := 72) h hx fun q' => ?_).mono (by omega)
    rw [hm]; subst e
    exact load_end h
  | f + 1, v, q, e => by
    have hm : more (a v) = true := hV.2.1 v (by omega)
    rw [loop, List.append_assoc]
    refine (load_square (n := 72 + (100 + 60 * steps k) * (f + 1)) h hx fun q' => ?_).mono (by rw [Nat.mul_succ _ (f + 1)]; omega)
    rw [hm]
    exact load_squares h hx hV (by omega)

end Lachesis.GemmListener
