import Kernels.Gemm.LoadingFill
import Kernels.Gemm.LoadingRest

/-! # The loading warp: square after square, for each rank

Written by `scripts/loading.py`. -/

namespace Lachesis.Gemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}


/-- The fillings that are left of a square's, `f + 1` of them, from the `j`-th on. -/
theorem fills_0 (h : Setup k d) (hr : rk k t.1 = 0) {v x c : Nat} (hx : x = if ln t = el t then 0 else 1) {G : Nat} (hG : G = v * steps k + steps k) {F : List Entry}
    (cont : ∀ q' : St, Go k d t a n 552 (m + steps k) 2 q' (lFull0 t a x v G c) F) :
    ∀ {f j : Nat} {q : St}, j + (f + 1) = steps k →
      (j < 8 → Go k d t a (n + 62 * (f + 1)) 448 (m + j) 2 q (lFill10 t a x v (v * steps k + j) j) (loop (fun j => load1 k t.1 (ln t) (el t) a v j (v * steps k + j) (m + j) (if j < 8 then 448 else 504)) (f + 1) j ++ F)) ∧
      (8 ≤ j → Go k d t a (n + 62 * (f + 1)) 504 (m + j) 2 q (lFill20 t a x v (v * steps k + j) j) (loop (fun j => load1 k t.1 (ln t) (el t) a v j (v * steps k + j) (m + j) (if j < 8 then 448 else 504)) (f + 1) j ++ F))
  | 0, j, q, hj => by
    have hm : m + steps k = m + j + 1 := by omega
    have hg : G = v * steps k + j + 1 := by omega
    subst hg; rw [hm] at cont
    refine ⟨fun h8 => ?_, fun h8 => ?_⟩
    · simp only [loop, List.append_nil, h8, ite_true]
      exact (fill1_0 (n := n + 11) h hr hx (by omega) slice_lt fun q' => (load_out1 h (by omega) (by omega) (cont q')).mono (by omega)).mono (by omega)
    · simp only [loop, List.append_nil, show ¬j < 8 by omega, ite_false]
      exact (fill2_0 (n := n + 11) h hr hx (by omega) slice_lt fun q' => (load_out2 h (by omega) (cont q')).mono (by omega)).mono (by omega)
  | f + 1, j, q, hj => by
    refine ⟨fun h8 => ?_, fun h8 => ?_⟩
    · rw [loop, List.append_assoc]; simp only [h8, ite_true]
      refine (fill1_0 (n := n + 62 * (f + 1) + 11) h hr hx (by omega) slice_lt fun q' => ?_).mono (by omega)
      have ih := fills_0 h hr hx hG cont (f := f) (j := j + 1) (q := q') (by omega)
      by_cases h9 : j + 1 < 8
      · exact (load_next1 h (by omega) (ih.1 h9)).mono (by omega)
      · obtain rfl : j = 7 := by omega
        have hfr := first_row (k := k) (c := t.1) (a := a) (v := v)
        exact load_on h (by omega) (by omega) (by omega) (ih.2 (by omega))
    · rw [loop, List.append_assoc]; simp only [show ¬j < 8 by omega, ite_false]
      refine (fill2_0 (n := n + 62 * (f + 1) + 11) h hr hx (by omega) slice_lt fun q' => ?_).mono (by omega)
      exact (load_next2 h (by omega) ((fills_0 h hr hx hG cont (f := f) (j := j + 1) (q := q') (by omega)).2 (by omega))).mono (by omega)

/-- A square. -/
theorem square_0 (h : Setup k d) (hr : rk k t.1 = 0) {v x c : Nat} (hx : x = if ln t = el t then 0 else 1)
    (cont : ∀ q' : St, if more (a v) then Go k d t a n 419 (m0 2 + (v + 1) * (steps k + 1)) 2 q' (lHead0 t a x (v + 1) ((v + 1) * steps k) c) F
      else Go k d t a n 656 (m0 2 + (v + 1) * (steps k + 1)) 2 q' [(349, 1 - (v + 1) * steps k / 8 % 2), (353, (v + 1) * steps k % 8)] F) :
    Go k d t a (n + (82 + 62 * steps k)) 419 (m0 2 + v * (steps k + 1)) 2 q (lHead0 t a x v (v * steps k) c) (loading k t.1 2 (ln t) (el t) a v ++ F) := by
  have hz := h.sizes
  obtain ⟨f, hf⟩ : ∃ f, steps k = f + 1 := ⟨steps k - 1, by omega⟩
  have hm : m0 2 + (v + 1) * (steps k + 1) = m0 2 + v * (steps k + 1) + steps k + 1 := by ring
  have hG : (v + 1) * steps k = v * steps k + steps k := by ring
  have hrk := h.rk_lt t.1
  rw [hm] at cont
  have last (q' : St) :=
    let c' := cont q'
    show Go k d t a (n + 52) 552 (m0 2 + v * (steps k + 1) + steps k) 2 q' (lFull0 t a x v ((v + 1) * steps k) c) _ from
    dite (turned k) (fun ht => dite (more (a v) = true) (fun hy => load_read1 (S := steps k) h hrk ht hy (by rw [ite_eq_left hy] at c'; exact c')) (fun hy => load_last1 (S := steps k) h hrk ht hy (by rw [ite_eq_right hy] at c'; exact c')))
      (fun ht => dite (more (a v) = true) (fun hy => (load_read0 (S := steps k) h hrk ht hy (by rw [ite_eq_left hy] at c'; exact c')).mono (by omega)) (fun hy => (load_last0 (S := steps k) h hrk ht hy (by rw [ite_eq_right hy] at c'; exact c')).mono (by omega)))
  have fills := (fills_0 (n := n + 52) (m := m0 2 + v * (steps k + 1)) (c := c) h hr hx hG last (f := f) (j := 0) (q := q) (by omega)).1 (by decide)
  have := load_head0 (v := v) h hr fills
  rw [← hf] at this
  have e : loading k t.1 2 (ln t) (el t) a v = [⟨v + 1, 0, 426, m0 2 + v * (steps k + 1), .wait (askedAt (v % 2)) (odd (v / 2)) .acquire .cta, false⟩, ⟨v + 1, 0, 428, m0 2 + v * (steps k + 1), .arrive 0 (goAt (v % 2)) 0 .release .cta, false⟩] ++ (loop (fun j => load1 k t.1 (ln t) (el t) a v j (v * steps k + j) (m0 2 + v * (steps k + 1) + j) (if j < 8 then 448 else 504)) (steps k) 0 ++ ([⟨v + 1, steps k + 1, 552, m0 2 + v * (steps k + 1) + steps k, .wbar, false⟩] ++ reading v (steps k + 1) (m0 2 + v * (steps k + 1) + steps k + 1) ![558, 561, 570, 571, 575])) := by
    unfold loading; simp only [hr, show (0 : Nat) = 0 by decide, ite_true, ite_false, List.append_assoc, List.nil_append]
  rw [e]
  simp only [Nat.add_zero] at this
  simp only [reading, List.append_assoc, List.cons_append, List.nil_append]
  refine Go.mono this ?_
  omega

theorem squares_0 (h : Setup k d) (hr : rk k t.1 = 0) {x : Nat} (hx : x = if ln t = el t then 0 else 1) {V : Nat} (hV : Visits a V) : ∀ {f v : Nat} {q : St}, v + (f + 1) = V →
    Go k d t a (72 + (82 + 62 * steps k) * (f + 1)) 419 (m0 2 + v * (steps k + 1)) 2 q (lHead0 t a x v (v * steps k) 0) (loop (loading k t.1 2 (ln t) (el t) a) (f + 1) v ++ closing k t.1 2 V)
  | 0, v, q, e => by
    have hm : more (a v) = false := by have := hV.2.2; rwa [← e] at this
    rw [loop, loop, List.append_nil]
    refine (square_0 (n := 72) h hr hx fun q' => ?_).mono (by omega)
    rw [hm]; subst e
    exact load_end h
  | f + 1, v, q, e => by
    have hm : more (a v) = true := hV.2.1 v (by omega)
    rw [loop, List.append_assoc]
    refine (square_0 (n := 72 + (82 + 62 * steps k) * (f + 1)) h hr hx fun q' => ?_).mono (by rw [Nat.mul_succ _ (f + 1)]; omega)
    rw [hm]
    exact squares_0 h hr hx hV (by omega)


/-- The fillings that are left of a square's, `f + 1` of them, from the `j`-th on. -/
theorem fills_1 (h : Setup k d) (hr : rk k t.1 = 1) {v x c : Nat} (hx : x = 1) {G : Nat} (hG : G = v * steps k + steps k) {F : List Entry}
    (cont : ∀ q' : St, Go k d t a n 552 (m + steps k) 2 q' (lFull1 t a x v G c) F) :
    ∀ {f j : Nat} {q : St}, j + (f + 1) = steps k →
      (j < 8 → Go k d t a (n + 62 * (f + 1)) 448 (m + j) 2 q (lFill11 t a x v (v * steps k + j) j) (loop (fun j => load1 k t.1 (ln t) (el t) a v j (v * steps k + j) (m + j) (if j < 8 then 448 else 504)) (f + 1) j ++ F)) ∧
      (8 ≤ j → Go k d t a (n + 62 * (f + 1)) 504 (m + j) 2 q (lFill21 t a x v (v * steps k + j) j) (loop (fun j => load1 k t.1 (ln t) (el t) a v j (v * steps k + j) (m + j) (if j < 8 then 448 else 504)) (f + 1) j ++ F))
  | 0, j, q, hj => by
    have hm : m + steps k = m + j + 1 := by omega
    have hg : G = v * steps k + j + 1 := by omega
    subst hg; rw [hm] at cont
    refine ⟨fun h8 => ?_, fun h8 => ?_⟩
    · simp only [loop, List.append_nil, h8, ite_true]
      exact (fill1_1 (n := n + 11) h hr hx (by omega) slice_lt fun q' => (load_out1 h (by omega) (by omega) (cont q')).mono (by omega)).mono (by omega)
    · simp only [loop, List.append_nil, show ¬j < 8 by omega, ite_false]
      exact (fill2_1 (n := n + 11) h hr hx (by omega) slice_lt fun q' => (load_out2 h (by omega) (cont q')).mono (by omega)).mono (by omega)
  | f + 1, j, q, hj => by
    refine ⟨fun h8 => ?_, fun h8 => ?_⟩
    · rw [loop, List.append_assoc]; simp only [h8, ite_true]
      refine (fill1_1 (n := n + 62 * (f + 1) + 11) h hr hx (by omega) slice_lt fun q' => ?_).mono (by omega)
      have ih := fills_1 h hr hx hG cont (f := f) (j := j + 1) (q := q') (by omega)
      by_cases h9 : j + 1 < 8
      · exact (load_next1 h (by omega) (ih.1 h9)).mono (by omega)
      · obtain rfl : j = 7 := by omega
        have hfr := first_row (k := k) (c := t.1) (a := a) (v := v)
        exact load_on h (by omega) (by omega) (by omega) (ih.2 (by omega))
    · rw [loop, List.append_assoc]; simp only [show ¬j < 8 by omega, ite_false]
      refine (fill2_1 (n := n + 62 * (f + 1) + 11) h hr hx (by omega) slice_lt fun q' => ?_).mono (by omega)
      exact (load_next2 h (by omega) ((fills_1 h hr hx hG cont (f := f) (j := j + 1) (q := q') (by omega)).2 (by omega))).mono (by omega)

/-- A square. -/
theorem square_1 (h : Setup k d) (hr : rk k t.1 = 1) {v x c : Nat} (hx : x = 1)
    (cont : ∀ q' : St, if more (a v) then Go k d t a n 419 (m0 2 + (v + 1) * (steps k + 1)) 2 q' (lHead1 t a x (v + 1) ((v + 1) * steps k) c) F
      else Go k d t a n 656 (m0 2 + (v + 1) * (steps k + 1)) 2 q' [(349, 1 - (v + 1) * steps k / 8 % 2), (353, (v + 1) * steps k % 8)] F) :
    Go k d t a (n + (82 + 62 * steps k)) 419 (m0 2 + v * (steps k + 1)) 2 q (lHead1 t a x v (v * steps k) c) (loading k t.1 2 (ln t) (el t) a v ++ F) := by
  have hz := h.sizes
  obtain ⟨f, hf⟩ : ∃ f, steps k = f + 1 := ⟨steps k - 1, by omega⟩
  have hm : m0 2 + (v + 1) * (steps k + 1) = m0 2 + v * (steps k + 1) + steps k + 1 := by ring
  have hG : (v + 1) * steps k = v * steps k + steps k := by ring
  have hrk := h.rk_lt t.1
  rw [hm] at cont
  have last (q' : St) :=
    let c' := cont q'
    show Go k d t a (n + 52) 552 (m0 2 + v * (steps k + 1) + steps k) 2 q' (lFull1 t a x v ((v + 1) * steps k) c) _ from
    dite (turned k) (fun ht => dite (more (a v) = true) (fun hy => load_read1 (S := steps k) h hrk ht hy (by rw [ite_eq_left hy] at c'; exact c')) (fun hy => load_last1 (S := steps k) h hrk ht hy (by rw [ite_eq_right hy] at c'; exact c')))
      (fun ht => dite (more (a v) = true) (fun hy => (load_read0 (S := steps k) h hrk ht hy (by rw [ite_eq_left hy] at c'; exact c')).mono (by omega)) (fun hy => (load_last0 (S := steps k) h hrk ht hy (by rw [ite_eq_right hy] at c'; exact c')).mono (by omega)))
  have fills := (fills_1 (n := n + 52) (m := m0 2 + v * (steps k + 1)) (c := c) h hr hx hG last (f := f) (j := 0) (q := q) (by omega)).1 (by decide)
  have := load_head1 (v := v) h hr fills
  rw [← hf] at this
  have e : loading k t.1 2 (ln t) (el t) a v = [] ++ (loop (fun j => load1 k t.1 (ln t) (el t) a v j (v * steps k + j) (m0 2 + v * (steps k + 1) + j) (if j < 8 then 448 else 504)) (steps k) 0 ++ ([⟨v + 1, steps k + 1, 552, m0 2 + v * (steps k + 1) + steps k, .wbar, false⟩] ++ reading v (steps k + 1) (m0 2 + v * (steps k + 1) + steps k + 1) ![558, 561, 570, 571, 575])) := by
    unfold loading; simp only [hr, show ¬(1 : Nat) = 0 by decide, ite_true, ite_false, List.append_assoc, List.nil_append]
  rw [e]
  simp only [Nat.add_zero] at this
  simp only [reading, List.append_assoc, List.cons_append, List.nil_append]
  refine Go.mono this ?_
  omega

theorem squares_1 (h : Setup k d) (hr : rk k t.1 = 1) {x : Nat} (hx : x = 1) {V : Nat} (hV : Visits a V) : ∀ {f v : Nat} {q : St}, v + (f + 1) = V →
    Go k d t a (72 + (82 + 62 * steps k) * (f + 1)) 419 (m0 2 + v * (steps k + 1)) 2 q (lHead1 t a x v (v * steps k) 0) (loop (loading k t.1 2 (ln t) (el t) a) (f + 1) v ++ closing k t.1 2 V)
  | 0, v, q, e => by
    have hm : more (a v) = false := by have := hV.2.2; rwa [← e] at this
    rw [loop, loop, List.append_nil]
    refine (square_1 (n := 72) h hr hx fun q' => ?_).mono (by omega)
    rw [hm]; subst e
    exact load_end h
  | f + 1, v, q, e => by
    have hm : more (a v) = true := hV.2.1 v (by omega)
    rw [loop, List.append_assoc]
    refine (square_1 (n := 72 + (82 + 62 * steps k) * (f + 1)) h hr hx fun q' => ?_).mono (by rw [Nat.mul_succ _ (f + 1)]; omega)
    rw [hm]
    exact squares_1 h hr hx hV (by omega)


/-- The fillings that are left of a square's, `f + 1` of them, from the `j`-th on. -/
theorem fills_2 (h : Setup k d) (hr : rk k t.1 = 2) {v x c : Nat} (hx : x = if ln t = el t then 0 else 1) {G : Nat} (hG : G = v * steps k + steps k) {F : List Entry}
    (cont : ∀ q' : St, Go k d t a n 552 (m + steps k) 2 q' (lFull2 t a x v G c) F) :
    ∀ {f j : Nat} {q : St}, j + (f + 1) = steps k →
      (j < 8 → Go k d t a (n + 62 * (f + 1)) 448 (m + j) 2 q (lFill12 t a x v (v * steps k + j) j) (loop (fun j => load1 k t.1 (ln t) (el t) a v j (v * steps k + j) (m + j) (if j < 8 then 448 else 504)) (f + 1) j ++ F)) ∧
      (8 ≤ j → Go k d t a (n + 62 * (f + 1)) 504 (m + j) 2 q (lFill22 t a x v (v * steps k + j) j) (loop (fun j => load1 k t.1 (ln t) (el t) a v j (v * steps k + j) (m + j) (if j < 8 then 448 else 504)) (f + 1) j ++ F))
  | 0, j, q, hj => by
    have hm : m + steps k = m + j + 1 := by omega
    have hg : G = v * steps k + j + 1 := by omega
    subst hg; rw [hm] at cont
    refine ⟨fun h8 => ?_, fun h8 => ?_⟩
    · simp only [loop, List.append_nil, h8, ite_true]
      exact (fill1_2 (n := n + 11) h hr hx (by omega) slice_lt fun q' => (load_out1 h (by omega) (by omega) (cont q')).mono (by omega)).mono (by omega)
    · simp only [loop, List.append_nil, show ¬j < 8 by omega, ite_false]
      exact (fill2_2 (n := n + 11) h hr hx (by omega) slice_lt fun q' => (load_out2 h (by omega) (cont q')).mono (by omega)).mono (by omega)
  | f + 1, j, q, hj => by
    refine ⟨fun h8 => ?_, fun h8 => ?_⟩
    · rw [loop, List.append_assoc]; simp only [h8, ite_true]
      refine (fill1_2 (n := n + 62 * (f + 1) + 11) h hr hx (by omega) slice_lt fun q' => ?_).mono (by omega)
      have ih := fills_2 h hr hx hG cont (f := f) (j := j + 1) (q := q') (by omega)
      by_cases h9 : j + 1 < 8
      · exact (load_next1 h (by omega) (ih.1 h9)).mono (by omega)
      · obtain rfl : j = 7 := by omega
        have hfr := first_row (k := k) (c := t.1) (a := a) (v := v)
        exact load_on h (by omega) (by omega) (by omega) (ih.2 (by omega))
    · rw [loop, List.append_assoc]; simp only [show ¬j < 8 by omega, ite_false]
      refine (fill2_2 (n := n + 62 * (f + 1) + 11) h hr hx (by omega) slice_lt fun q' => ?_).mono (by omega)
      exact (load_next2 h (by omega) ((fills_2 h hr hx hG cont (f := f) (j := j + 1) (q := q') (by omega)).2 (by omega))).mono (by omega)

/-- A square. -/
theorem square_2 (h : Setup k d) (hr : rk k t.1 = 2) {v x c : Nat} (hx : x = if ln t = el t then 0 else 1)
    (cont : ∀ q' : St, if more (a v) then Go k d t a n 419 (m0 2 + (v + 1) * (steps k + 1)) 2 q' (lHead2 t a x (v + 1) ((v + 1) * steps k) c) F
      else Go k d t a n 656 (m0 2 + (v + 1) * (steps k + 1)) 2 q' [(349, 1 - (v + 1) * steps k / 8 % 2), (353, (v + 1) * steps k % 8)] F) :
    Go k d t a (n + (82 + 62 * steps k)) 419 (m0 2 + v * (steps k + 1)) 2 q (lHead2 t a x v (v * steps k) c) (loading k t.1 2 (ln t) (el t) a v ++ F) := by
  have hz := h.sizes
  obtain ⟨f, hf⟩ : ∃ f, steps k = f + 1 := ⟨steps k - 1, by omega⟩
  have hm : m0 2 + (v + 1) * (steps k + 1) = m0 2 + v * (steps k + 1) + steps k + 1 := by ring
  have hG : (v + 1) * steps k = v * steps k + steps k := by ring
  have hrk := h.rk_lt t.1
  rw [hm] at cont
  have last (q' : St) :=
    let c' := cont q'
    show Go k d t a (n + 52) 552 (m0 2 + v * (steps k + 1) + steps k) 2 q' (lFull2 t a x v ((v + 1) * steps k) c) _ from
    dite (turned k) (fun ht => dite (more (a v) = true) (fun hy => load_read1 (S := steps k) h hrk ht hy (by rw [ite_eq_left hy] at c'; exact c')) (fun hy => load_last1 (S := steps k) h hrk ht hy (by rw [ite_eq_right hy] at c'; exact c')))
      (fun ht => dite (more (a v) = true) (fun hy => (load_read0 (S := steps k) h hrk ht hy (by rw [ite_eq_left hy] at c'; exact c')).mono (by omega)) (fun hy => (load_last0 (S := steps k) h hrk ht hy (by rw [ite_eq_right hy] at c'; exact c')).mono (by omega)))
  have fills := (fills_2 (n := n + 52) (m := m0 2 + v * (steps k + 1)) (c := c) h hr hx hG last (f := f) (j := 0) (q := q) (by omega)).1 (by decide)
  have := load_head2 (v := v) h hr fills
  rw [← hf] at this
  have e : loading k t.1 2 (ln t) (el t) a v = [] ++ (loop (fun j => load1 k t.1 (ln t) (el t) a v j (v * steps k + j) (m0 2 + v * (steps k + 1) + j) (if j < 8 then 448 else 504)) (steps k) 0 ++ ([⟨v + 1, steps k + 1, 552, m0 2 + v * (steps k + 1) + steps k, .wbar, false⟩] ++ reading v (steps k + 1) (m0 2 + v * (steps k + 1) + steps k + 1) ![558, 561, 570, 571, 575])) := by
    unfold loading; simp only [hr, show ¬(2 : Nat) = 0 by decide, ite_true, ite_false, List.append_assoc, List.nil_append]
  rw [e]
  simp only [Nat.add_zero] at this
  simp only [reading, List.append_assoc, List.cons_append, List.nil_append]
  refine Go.mono this ?_
  omega

theorem squares_2 (h : Setup k d) (hr : rk k t.1 = 2) {x : Nat} (hx : x = if ln t = el t then 0 else 1) {V : Nat} (hV : Visits a V) : ∀ {f v : Nat} {q : St}, v + (f + 1) = V →
    Go k d t a (72 + (82 + 62 * steps k) * (f + 1)) 419 (m0 2 + v * (steps k + 1)) 2 q (lHead2 t a x v (v * steps k) 0) (loop (loading k t.1 2 (ln t) (el t) a) (f + 1) v ++ closing k t.1 2 V)
  | 0, v, q, e => by
    have hm : more (a v) = false := by have := hV.2.2; rwa [← e] at this
    rw [loop, loop, List.append_nil]
    refine (square_2 (n := 72) h hr hx fun q' => ?_).mono (by omega)
    rw [hm]; subst e
    exact load_end h
  | f + 1, v, q, e => by
    have hm : more (a v) = true := hV.2.1 v (by omega)
    rw [loop, List.append_assoc]
    refine (square_2 (n := 72 + (82 + 62 * steps k) * (f + 1)) h hr hx fun q' => ?_).mono (by rw [Nat.mul_succ _ (f + 1)]; omega)
    rw [hm]
    exact squares_2 h hr hx hV (by omega)


/-- The fillings that are left of a square's, `f + 1` of them, from the `j`-th on. -/
theorem fills_3 (h : Setup k d) (hr : rk k t.1 = 3) {v x c : Nat} (hx : x = 1) {G : Nat} (hG : G = v * steps k + steps k) {F : List Entry}
    (cont : ∀ q' : St, Go k d t a n 552 (m + steps k) 2 q' (lFull3 t a x v G c) F) :
    ∀ {f j : Nat} {q : St}, j + (f + 1) = steps k →
      (j < 8 → Go k d t a (n + 62 * (f + 1)) 448 (m + j) 2 q (lFill13 t a x v (v * steps k + j) j) (loop (fun j => load1 k t.1 (ln t) (el t) a v j (v * steps k + j) (m + j) (if j < 8 then 448 else 504)) (f + 1) j ++ F)) ∧
      (8 ≤ j → Go k d t a (n + 62 * (f + 1)) 504 (m + j) 2 q (lFill23 t a x v (v * steps k + j) j) (loop (fun j => load1 k t.1 (ln t) (el t) a v j (v * steps k + j) (m + j) (if j < 8 then 448 else 504)) (f + 1) j ++ F))
  | 0, j, q, hj => by
    have hm : m + steps k = m + j + 1 := by omega
    have hg : G = v * steps k + j + 1 := by omega
    subst hg; rw [hm] at cont
    refine ⟨fun h8 => ?_, fun h8 => ?_⟩
    · simp only [loop, List.append_nil, h8, ite_true]
      exact (fill1_3 (n := n + 11) h hr hx (by omega) slice_lt fun q' => (load_out1 h (by omega) (by omega) (cont q')).mono (by omega)).mono (by omega)
    · simp only [loop, List.append_nil, show ¬j < 8 by omega, ite_false]
      exact (fill2_3 (n := n + 11) h hr hx (by omega) slice_lt fun q' => (load_out2 h (by omega) (cont q')).mono (by omega)).mono (by omega)
  | f + 1, j, q, hj => by
    refine ⟨fun h8 => ?_, fun h8 => ?_⟩
    · rw [loop, List.append_assoc]; simp only [h8, ite_true]
      refine (fill1_3 (n := n + 62 * (f + 1) + 11) h hr hx (by omega) slice_lt fun q' => ?_).mono (by omega)
      have ih := fills_3 h hr hx hG cont (f := f) (j := j + 1) (q := q') (by omega)
      by_cases h9 : j + 1 < 8
      · exact (load_next1 h (by omega) (ih.1 h9)).mono (by omega)
      · obtain rfl : j = 7 := by omega
        have hfr := first_row (k := k) (c := t.1) (a := a) (v := v)
        exact load_on h (by omega) (by omega) (by omega) (ih.2 (by omega))
    · rw [loop, List.append_assoc]; simp only [show ¬j < 8 by omega, ite_false]
      refine (fill2_3 (n := n + 62 * (f + 1) + 11) h hr hx (by omega) slice_lt fun q' => ?_).mono (by omega)
      exact (load_next2 h (by omega) ((fills_3 h hr hx hG cont (f := f) (j := j + 1) (q := q') (by omega)).2 (by omega))).mono (by omega)

/-- A square. -/
theorem square_3 (h : Setup k d) (hr : rk k t.1 = 3) {v x c : Nat} (hx : x = 1)
    (cont : ∀ q' : St, if more (a v) then Go k d t a n 419 (m0 2 + (v + 1) * (steps k + 1)) 2 q' (lHead3 t a x (v + 1) ((v + 1) * steps k) c) F
      else Go k d t a n 656 (m0 2 + (v + 1) * (steps k + 1)) 2 q' [(349, 1 - (v + 1) * steps k / 8 % 2), (353, (v + 1) * steps k % 8)] F) :
    Go k d t a (n + (82 + 62 * steps k)) 419 (m0 2 + v * (steps k + 1)) 2 q (lHead3 t a x v (v * steps k) c) (loading k t.1 2 (ln t) (el t) a v ++ F) := by
  have hz := h.sizes
  obtain ⟨f, hf⟩ : ∃ f, steps k = f + 1 := ⟨steps k - 1, by omega⟩
  have hm : m0 2 + (v + 1) * (steps k + 1) = m0 2 + v * (steps k + 1) + steps k + 1 := by ring
  have hG : (v + 1) * steps k = v * steps k + steps k := by ring
  have hrk := h.rk_lt t.1
  rw [hm] at cont
  have last (q' : St) :=
    let c' := cont q'
    show Go k d t a (n + 52) 552 (m0 2 + v * (steps k + 1) + steps k) 2 q' (lFull3 t a x v ((v + 1) * steps k) c) _ from
    dite (turned k) (fun ht => dite (more (a v) = true) (fun hy => load_read1 (S := steps k) h hrk ht hy (by rw [ite_eq_left hy] at c'; exact c')) (fun hy => load_last1 (S := steps k) h hrk ht hy (by rw [ite_eq_right hy] at c'; exact c')))
      (fun ht => dite (more (a v) = true) (fun hy => (load_read0 (S := steps k) h hrk ht hy (by rw [ite_eq_left hy] at c'; exact c')).mono (by omega)) (fun hy => (load_last0 (S := steps k) h hrk ht hy (by rw [ite_eq_right hy] at c'; exact c')).mono (by omega)))
  have fills := (fills_3 (n := n + 52) (m := m0 2 + v * (steps k + 1)) (c := c) h hr hx hG last (f := f) (j := 0) (q := q) (by omega)).1 (by decide)
  have := load_head3 (v := v) h hr fills
  rw [← hf] at this
  have e : loading k t.1 2 (ln t) (el t) a v = [] ++ (loop (fun j => load1 k t.1 (ln t) (el t) a v j (v * steps k + j) (m0 2 + v * (steps k + 1) + j) (if j < 8 then 448 else 504)) (steps k) 0 ++ ([⟨v + 1, steps k + 1, 552, m0 2 + v * (steps k + 1) + steps k, .wbar, false⟩] ++ reading v (steps k + 1) (m0 2 + v * (steps k + 1) + steps k + 1) ![558, 561, 570, 571, 575])) := by
    unfold loading; simp only [hr, show ¬(3 : Nat) = 0 by decide, ite_true, ite_false, List.append_assoc, List.nil_append]
  rw [e]
  simp only [Nat.add_zero] at this
  simp only [reading, List.append_assoc, List.cons_append, List.nil_append]
  refine Go.mono this ?_
  omega

theorem squares_3 (h : Setup k d) (hr : rk k t.1 = 3) {x : Nat} (hx : x = 1) {V : Nat} (hV : Visits a V) : ∀ {f v : Nat} {q : St}, v + (f + 1) = V →
    Go k d t a (72 + (82 + 62 * steps k) * (f + 1)) 419 (m0 2 + v * (steps k + 1)) 2 q (lHead3 t a x v (v * steps k) 0) (loop (loading k t.1 2 (ln t) (el t) a) (f + 1) v ++ closing k t.1 2 V)
  | 0, v, q, e => by
    have hm : more (a v) = false := by have := hV.2.2; rwa [← e] at this
    rw [loop, loop, List.append_nil]
    refine (square_3 (n := 72) h hr hx fun q' => ?_).mono (by omega)
    rw [hm]; subst e
    exact load_end h
  | f + 1, v, q, e => by
    have hm : more (a v) = true := hV.2.1 v (by omega)
    rw [loop, List.append_assoc]
    refine (square_3 (n := 72 + (82 + 62 * steps k) * (f + 1)) h hr hx fun q' => ?_).mono (by rw [Nat.mul_succ _ (f + 1)]; omega)
    rw [hm]
    exact squares_3 h hr hx hV (by omega)

end
end Lachesis.Gemm
