import Kernels.GemmListener.ListeningLines

/-! # The listening warp -/

namespace Lachesis.GemmListener
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m p v : Nat} {q : St} {F : List Entry}

/-- A step of the elected lane. -/
theorem hear_step (h : Setup k d) (hr : rk k t.1 % 2 = p) (hq : q.fl = true) {g j : Nat} (hj : j < steps k)
    (cont : if j + 1 = steps k then Go k d t a n 1907 m 2 q (hearHead t p v g) F else Go k d t a n 1872 m 2 q (hearStep t p v g (j + 1)) F) :
    Go k d t a (n + 29) 1872 m 2 q (hearStep t p v g j) (hear1 k t.1 v j (g + j) m ++ F) := by
  obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
  · unfold hear1; simp only [hr, show ¬(0 : Nat) = 1 by decide, ite_false]
    split at cont
    · exact (hear_s01 h hr hq (by assumption) cont).mono (by omega)
    · exact (hear_s00 h hr hq (by omega) cont).mono (by omega)
  · unfold hear1; simp only [hr, ite_true]
    split at cont
    · exact hear_s11 h hr hq (by assumption) cont
    · exact hear_s10 h hr hq (by omega) cont

/-- The steps that are left of a square, `f + 1` of them, from the `j`-th on. -/
theorem hear_steps (h : Setup k d) (hr : rk k t.1 % 2 = p) (hq : q.fl = true) {g : Nat} (cont : Go k d t a n 1907 m 2 q (hearHead t p v g) F) :
    ∀ {f j : Nat}, j + (f + 1) = steps k → Go k d t a (n + 29 * (f + 1)) 1872 m 2 q (hearStep t p v g j) (loop (fun j => hear1 k t.1 v j (g + j) m) (f + 1) j ++ F)
  | 0, j, e => by
    rw [loop, loop, List.append_nil]
    exact hear_step h hr hq (by omega) (by rw [ite_eq_left (by omega)]; exact cont)
  | f + 1, j, e => by
    rw [loop, List.append_assoc]
    exact hear_step (n := n + 29 * (f + 1)) h hr hq (by omega) (by rw [ite_eq_right (by omega)]; exact hear_steps h hr hq cont (by omega))

/-- A square: the elected lane does its steps, the others go on to the meeting behind them. -/
theorem hear_square (h : Setup k d) (hr : rk k t.1 % 2 = p)
    (cont : ∀ q' : St, if more (a v) then Go k d t a n 1859 (m0 3 + (v + 1) * 2) 2 q' (hearHead t p (v + 1) ((v + 1) * steps k)) F else Go k d t a n 1950 (m0 3 + (v + 1) * 2) 2 q' [] F) :
    Go k d t a (n + (60 + 29 * steps k)) 1859 (m0 3 + v * 2) 2 q (hearHead t p v (v * steps k)) (listening k t.1 3 v ++ F) := by
  have hz := h.sizes
  obtain ⟨f, hf⟩ : ∃ f, steps k = f + 1 := ⟨steps k - 1, by omega⟩
  rw [show m0 3 + (v + 1) * 2 = m0 3 + v * 2 + 1 + 1 by omega, show (v + 1) * steps k = v * steps k + steps k by ring] at cont
  have tail (q' : St) :=
    let c := cont q'
    show Go k d t a (n + 45) 1907 (m0 3 + v * 2 + 1) 2 q' (hearHead t p v (v * steps k)) _ from
    dite (more (a v) = true) (fun hy => (hear_c1 (S := steps k) h hy (by rw [ite_eq_left hy] at c; exact c)).mono (by omega)) (fun hy => (hear_c0 (S := steps k) h hy (by rw [ite_eq_right hy] at c; exact c)).mono (by omega))
  unfold listening
  simp only [reading, List.append_assoc, List.cons_append, List.nil_append]
  refine (hear_a (n := n + 45 + 29 * steps k + 8) h fun u z => ?_).mono (by omega)
  by_cases hu : u = 0
  · have L := loop_length (st := fun j => hear1 k t.1 v j (v * steps k + j) (m0 3 + v * 2 + 1)) (c := 5) (fun _ => hear1_length) (f := steps k) (g := 0)
    exact (Go.leaves (by simp [hu]) (fun x hx => by obtain ⟨i, -, -, hx⟩ := mem_loop.1 hx; exact hear1_lead x hx) (hear_b0 h hu (tail _))).mono (by omega)
  · refine hear_b1 h hu ?_
    have := hear_steps (j := 0) h hr (by simpa using hu) (tail { q with fl := u != 0 }) (f := f) (by omega)
    rw [← hf] at this
    exact this

theorem hear_squares (h : Setup k d) (hr : rk k t.1 % 2 = p) {V : Nat} (hV : Visits a V) : ∀ {f v : Nat} {q : St}, v + (f + 1) = V →
    Go k d t a (2 + (60 + 29 * steps k) * (f + 1)) 1859 (m0 3 + v * 2) 2 q (hearHead t p v (v * steps k)) (loop (listening k t.1 3) (f + 1) v)
  | 0, v, q, e => by
    have hm : more (a v) = false := by have := hV.2.2; rwa [← e] at this
    rw [loop, loop]
    refine (hear_square (n := 2) h hr fun q' => ?_).mono (by omega)
    rw [hm]; exact Go.exit (n := 0) h rfl rfl
  | f + 1, v, q, e => by
    have hm : more (a v) = true := hV.2.1 v (by omega)
    rw [loop]
    refine (hear_square (n := 2 + (60 + 29 * steps k) * (f + 1)) h hr fun q' => ?_).mono (by rw [Nat.mul_succ _ (f + 1)]; omega)
    rw [hm]; exact hear_squares h hr hV (by omega)

/-- **The warp that listens.** -/
theorem listening_walk (h : Setup k d) (hw : wp t = 3) : Role k d t := by
  intro V
  refine ⟨60 + (2 + (60 + 29 * steps k) * V), fun a hV f => ?_⟩
  obtain ⟨f', rfl⟩ : ∃ f', V = f' + 1 := ⟨V - 1, by have := hV.1; omega⟩
  rw [hw]
  simp only [before, visit, closing, show ¬(3 : Nat) = 0 by decide, show ¬(3 : Nat) = 1 by decide, show ¬(3 : Nat) = 2 by decide, show ¬4 ≤ (3 : Nat) by decide, false_and, ite_true, ite_false, List.nil_append, List.append_nil]
  obtain hr | hr := Nat.mod_two_eq_zero_or_one (rk k t.1)
  all_goals
    have S := hear_squares (q := { fl := f }) h hr hV (f := f') (v := 0) (by omega)
    simp only [Nat.zero_mul, Nat.add_zero] at S
  · exact (Go.sel (by simp [Keeps, regsOpen, hw, hr, List.lookup]) (hear_in0 h S)).mono (by omega)
  · exact (Go.sel (by simp [Keeps, regsOpen, hw, hr, List.lookup]) (hear_in1 h S)).mono (by omega)

end Lachesis.GemmListener
