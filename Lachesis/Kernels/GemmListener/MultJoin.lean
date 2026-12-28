import Kernels.GemmListener.MultStep

/-! # The multiplying warp: square after square, for each rank

Written by `scripts/multiplying.py`. -/

namespace Lachesis.GemmListener
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}


theorem mul_steps0 (h : Setup k d) (hr : rk k t.1 = 0) {v y : Nat} {F : List Entry} {G : Nat} (hG : G = v * steps k + steps k)
    (cont : ∀ f : Bool, Go k d t a n 1011 (m + 5 * steps k) 2 { q with fl := f } (mFull0 t a q.ptr v G y) F) :
    ∀ {i j : Nat} {f : Bool}, j + (i + 1) = steps k →
      Go k d t a (n + 114 * (i + 1)) 897 (m + 5 * j) 2 { q with fl := f } (mStep0 t a q.ptr v (v * steps k + j) j y) (loop (fun j => mul1 k v j (v * steps k + j) (m + 5 * j)) (i + 1) j ++ F)
  | 0, j, f, hj => by
    rw [loop, loop, List.append_nil]
    refine (mul_step0 (n := n) h (by omega) fun f' => ?_).mono (by omega)
    have := cont f'
    rw [show m + 5 * steps k = m + 5 * j + 5 by omega, show G = v * steps k + j + 1 by omega] at this
    rw [ite_eq_left (by omega)]; exact this
  | i + 1, j, f, hj => by
    rw [loop, List.append_assoc]
    refine (mul_step0 (n := n + 114 * (i + 1)) h (by omega) fun f' => ?_).mono (by omega)
    rw [ite_eq_right (by omega)]
    exact mul_steps0 h hr hG cont (i := i) (j := j + 1) (by omega)

/-- A square, in a pair's first block. -/
theorem mul_square0 (h : Setup k d) (hr : rk k t.1 = 0) {v y : Nat} {f : Bool} {F : List Entry}
    (cont : ∀ f : Bool, if more (a v) then Go k d t a n 849 (m0 0 + 3 + (v + 1) * (5 * steps k + 1)) 2 { q with fl := f } (mHead0 k q.ptr (v + 1) ((v + 1) * steps k) (y + steps k)) F
      else Go k d t a n 1033 (m0 0 + 3 + (v + 1) * (5 * steps k + 1)) 2 { q with fl := f } [(24, 0), (25, 1), (691, q.ptr), (712, 1 - (v + 1) / 4 % 2), (713, (v + 1) % 4)] F) :
    Go k d t a (n + (103 + 114 * steps k)) 849 (m0 0 + 3 + v * (5 * steps k + 1)) 2 { q with fl := f } (mHead0 k q.ptr v (v * steps k) y) (multiplying k t.1 0 v ++ F) := by
  have hz := h.sizes
  obtain ⟨i, hi⟩ : ∃ i, steps k = i + 1 := ⟨steps k - 1, by omega⟩
  have hm : m0 0 + 3 + (v + 1) * (5 * steps k + 1) = m0 0 + 3 + v * (5 * steps k + 1) + 5 * steps k + 1 := by ring
  have hG : (v + 1) * steps k = v * steps k + steps k := by ring
  rw [hm] at cont
  have last (u z : Nat) :=
    let c := cont (u != 0)
    show Go k d t a (n + 30) 1015 (m0 0 + 3 + v * (5 * steps k + 1) + 5 * steps k + 1) 2 { q with fl := u != 0 } _ _ from
    dite (more (a v) = true) (fun hy =>
        let c' := mul_t1 h hy (by rw [ite_eq_left hy] at c; exact c)
        dite (u = 0) (fun hu => (mul_e00 (S := steps k) (z := z) h hu (by simp [hu]) c').mono (by omega)) (fun hu => (mul_e01 (S := steps k) (z := z) h hu (by simpa using hu) c').mono (by omega)))
      (fun hy =>
        let c' := mul_t0 h hy (by rw [ite_eq_right hy] at c; exact c)
        dite (u = 0) (fun hu => (mul_e00 (S := steps k) (z := z) h hu (by simp [hu]) c').mono (by omega)) (fun hu => (mul_e01 (S := steps k) (z := z) h hu (by simpa using hu) c').mono (by omega)))
  have full (f : Bool) :=
    show Go k d t a (n + 40) 1011 (m0 0 + 3 + v * (5 * steps k + 1) + 5 * steps k) 2 { q with fl := f } (mFull0 t a q.ptr v ((v + 1) * steps k) y) _ from
    (mul_d (S := steps k) (q := { q with fl := f }) h last).mono (by omega)
  have all := mul_steps0 h hr hG full (i := i) (j := 0) (f := f) (by omega)
  rw [← hi] at all
  have e1 : multiplying k t.1 0 v = [⟨v + 1, 0, 855, m0 0 + 3 + v * (5 * steps k + 1), .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩, ⟨v + 1, 0, 858, m0 0 + 3 + v * (5 * steps k + 1), .answer (v % 2) v, false⟩, ⟨v + 1, 0, 867, m0 0 + 3 + v * (5 * steps k + 1), .fence (.proxy (.sp .shared)), false⟩,
      ⟨v + 1, 0, 868, m0 0 + 3 + v * (5 * steps k + 1), .fence (.restricted (.sharedCta true)), false⟩, ⟨v + 1, 0, 872, m0 0 + 3 + v * (5 * steps k + 1), .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩, ⟨v + 1, 0, 882, m0 0 + 3 + v * (5 * steps k + 1), .query (fullAt (v * steps k % 8)) (odd (v * steps k / 8 + 1)) .cta, false⟩, ⟨v + 1, 0, 890, m0 0 + 3 + v * (5 * steps k + 1), .wait (temptyAt (v % 4)) (odd (v / 4)) .relaxed .cluster, false⟩] ++
      (loop (fun j => mul1 k v j (v * steps k + j) (m0 0 + 3 + v * (5 * steps k + 1) + 5 * j)) (steps k) 0 ++ [⟨v + 1, steps k + 1, 1014, m0 0 + 3 + v * (5 * steps k + 1) + 5 * steps k, .elect, false⟩, ⟨v + 1, steps k + 1, 1021, m0 0 + 3 + v * (5 * steps k + 1) + 5 * steps k + 1, .commit (tfullAt (v % 4)) [0, 1], true⟩]) := by
    unfold multiplying; simp only [hr, show (0 : Nat) % 2 = 0 by decide, ite_true]; simp only [reading, List.append_assoc]; rfl
  rw [e1]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  by_cases hy : more (a v) = true
  · refine Go.mono (mul_read11 (q := { q with fl := f }) (g := v * steps k) h hy all) ?_; omega
  · refine Go.mono (mul_read01 (q := { q with fl := f }) (g := v * steps k) h hy all) ?_; omega


/-- A square, in a pair's other block: only the answer. -/
theorem mul_square1 (h : Setup k d) (hr : rk k t.1 = 1) {v : Nat} {F : List Entry}
    (cont : if more (a v) then Go k d t a n 849 (m0 0 + 3) 2 q (mHead1 k q.ptr (v + 1) 0 0) F
      else Go k d t a n 1033 (m0 0 + 3) 2 q [(24, 1), (25, 0), (691, q.ptr), (712, 1 - (v + 1) / 4 % 2), (713, (v + 1) % 4)] F) :
    Go k d t a (n + 60) 849 (m0 0 + 3) 2 q (mHead1 k q.ptr v 0 0) (multiplying k t.1 0 v ++ F) := by
  have e1 : multiplying k t.1 0 v = reading v 0 (m0 0 + 3) ![855, 858, 867, 868, 872] := by
    unfold multiplying; simp only [hr, show ¬(1 : Nat) % 2 = 0 by decide, ite_false]
  rw [e1]; unfold reading; simp only [List.cons_append, List.nil_append]
  by_cases hy : more (a v) = true
  · refine Go.mono (mul_read10 h hy (mul_t1 h hy (by rw [ite_eq_left hy] at cont; exact cont))) ?_; omega
  · refine Go.mono (mul_read00 h hy (mul_t0 h hy (by rw [ite_eq_right hy] at cont; exact cont))) ?_; omega


theorem mul_steps2 (h : Setup k d) (hr : rk k t.1 = 2) {v y : Nat} {F : List Entry} {G : Nat} (hG : G = v * steps k + steps k)
    (cont : ∀ f : Bool, Go k d t a n 1011 (m + 5 * steps k) 2 { q with fl := f } (mFull2 t a q.ptr v G y) F) :
    ∀ {i j : Nat} {f : Bool}, j + (i + 1) = steps k →
      Go k d t a (n + 114 * (i + 1)) 897 (m + 5 * j) 2 { q with fl := f } (mStep2 t a q.ptr v (v * steps k + j) j y) (loop (fun j => mul1 k v j (v * steps k + j) (m + 5 * j)) (i + 1) j ++ F)
  | 0, j, f, hj => by
    rw [loop, loop, List.append_nil]
    refine (mul_step2 (n := n) h (by omega) fun f' => ?_).mono (by omega)
    have := cont f'
    rw [show m + 5 * steps k = m + 5 * j + 5 by omega, show G = v * steps k + j + 1 by omega] at this
    rw [ite_eq_left (by omega)]; exact this
  | i + 1, j, f, hj => by
    rw [loop, List.append_assoc]
    refine (mul_step2 (n := n + 114 * (i + 1)) h (by omega) fun f' => ?_).mono (by omega)
    rw [ite_eq_right (by omega)]
    exact mul_steps2 h hr hG cont (i := i) (j := j + 1) (by omega)

/-- A square, in a pair's first block. -/
theorem mul_square2 (h : Setup k d) (hr : rk k t.1 = 2) {v y : Nat} {f : Bool} {F : List Entry}
    (cont : ∀ f : Bool, if more (a v) then Go k d t a n 849 (m0 0 + 3 + (v + 1) * (5 * steps k + 1)) 2 { q with fl := f } (mHead2 k q.ptr (v + 1) ((v + 1) * steps k) (y + steps k)) F
      else Go k d t a n 1033 (m0 0 + 3 + (v + 1) * (5 * steps k + 1)) 2 { q with fl := f } [(24, 0), (25, 3), (691, q.ptr), (712, 1 - (v + 1) / 4 % 2), (713, (v + 1) % 4)] F) :
    Go k d t a (n + (103 + 114 * steps k)) 849 (m0 0 + 3 + v * (5 * steps k + 1)) 2 { q with fl := f } (mHead2 k q.ptr v (v * steps k) y) (multiplying k t.1 0 v ++ F) := by
  have hz := h.sizes
  obtain ⟨i, hi⟩ : ∃ i, steps k = i + 1 := ⟨steps k - 1, by omega⟩
  have hm : m0 0 + 3 + (v + 1) * (5 * steps k + 1) = m0 0 + 3 + v * (5 * steps k + 1) + 5 * steps k + 1 := by ring
  have hG : (v + 1) * steps k = v * steps k + steps k := by ring
  rw [hm] at cont
  have last (u z : Nat) :=
    let c := cont (u != 0)
    show Go k d t a (n + 30) 1015 (m0 0 + 3 + v * (5 * steps k + 1) + 5 * steps k + 1) 2 { q with fl := u != 0 } _ _ from
    dite (more (a v) = true) (fun hy =>
        let c' := mul_t1 h hy (by rw [ite_eq_left hy] at c; exact c)
        dite (u = 0) (fun hu => (mul_e20 (S := steps k) (z := z) h hu (by simp [hu]) c').mono (by omega)) (fun hu => (mul_e21 (S := steps k) (z := z) h hu (by simpa using hu) c').mono (by omega)))
      (fun hy =>
        let c' := mul_t0 h hy (by rw [ite_eq_right hy] at c; exact c)
        dite (u = 0) (fun hu => (mul_e20 (S := steps k) (z := z) h hu (by simp [hu]) c').mono (by omega)) (fun hu => (mul_e21 (S := steps k) (z := z) h hu (by simpa using hu) c').mono (by omega)))
  have full (f : Bool) :=
    show Go k d t a (n + 40) 1011 (m0 0 + 3 + v * (5 * steps k + 1) + 5 * steps k) 2 { q with fl := f } (mFull2 t a q.ptr v ((v + 1) * steps k) y) _ from
    (mul_d (S := steps k) (q := { q with fl := f }) h last).mono (by omega)
  have all := mul_steps2 h hr hG full (i := i) (j := 0) (f := f) (by omega)
  rw [← hi] at all
  have e1 : multiplying k t.1 0 v = [⟨v + 1, 0, 855, m0 0 + 3 + v * (5 * steps k + 1), .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩, ⟨v + 1, 0, 858, m0 0 + 3 + v * (5 * steps k + 1), .answer (v % 2) v, false⟩, ⟨v + 1, 0, 867, m0 0 + 3 + v * (5 * steps k + 1), .fence (.proxy (.sp .shared)), false⟩,
      ⟨v + 1, 0, 868, m0 0 + 3 + v * (5 * steps k + 1), .fence (.restricted (.sharedCta true)), false⟩, ⟨v + 1, 0, 872, m0 0 + 3 + v * (5 * steps k + 1), .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩, ⟨v + 1, 0, 882, m0 0 + 3 + v * (5 * steps k + 1), .query (fullAt (v * steps k % 8)) (odd (v * steps k / 8 + 1)) .cta, false⟩, ⟨v + 1, 0, 890, m0 0 + 3 + v * (5 * steps k + 1), .wait (temptyAt (v % 4)) (odd (v / 4)) .relaxed .cluster, false⟩] ++
      (loop (fun j => mul1 k v j (v * steps k + j) (m0 0 + 3 + v * (5 * steps k + 1) + 5 * j)) (steps k) 0 ++ [⟨v + 1, steps k + 1, 1014, m0 0 + 3 + v * (5 * steps k + 1) + 5 * steps k, .elect, false⟩, ⟨v + 1, steps k + 1, 1021, m0 0 + 3 + v * (5 * steps k + 1) + 5 * steps k + 1, .commit (tfullAt (v % 4)) [2, 3], true⟩]) := by
    unfold multiplying; simp only [hr, show (2 : Nat) % 2 = 0 by decide, ite_true]; simp only [reading, List.append_assoc]; rfl
  rw [e1]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  by_cases hy : more (a v) = true
  · refine Go.mono (mul_read11 (q := { q with fl := f }) (g := v * steps k) h hy all) ?_; omega
  · refine Go.mono (mul_read01 (q := { q with fl := f }) (g := v * steps k) h hy all) ?_; omega


/-- A square, in a pair's other block: only the answer. -/
theorem mul_square3 (h : Setup k d) (hr : rk k t.1 = 3) {v : Nat} {F : List Entry}
    (cont : if more (a v) then Go k d t a n 849 (m0 0 + 3) 2 q (mHead3 k q.ptr (v + 1) 0 0) F
      else Go k d t a n 1033 (m0 0 + 3) 2 q [(24, 1), (25, 2), (691, q.ptr), (712, 1 - (v + 1) / 4 % 2), (713, (v + 1) % 4)] F) :
    Go k d t a (n + 60) 849 (m0 0 + 3) 2 q (mHead3 k q.ptr v 0 0) (multiplying k t.1 0 v ++ F) := by
  have e1 : multiplying k t.1 0 v = reading v 0 (m0 0 + 3) ![855, 858, 867, 868, 872] := by
    unfold multiplying; simp only [hr, show ¬(3 : Nat) % 2 = 0 by decide, ite_false]
  rw [e1]; unfold reading; simp only [List.cons_append, List.nil_append]
  by_cases hy : more (a v) = true
  · refine Go.mono (mul_read10 h hy (mul_t1 h hy (by rw [ite_eq_left hy] at cont; exact cont))) ?_; omega
  · refine Go.mono (mul_read00 h hy (mul_t0 h hy (by rw [ite_eq_right hy] at cont; exact cont))) ?_; omega

end
end Lachesis.GemmListener
