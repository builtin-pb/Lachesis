import Kernels.Gemm.MultLines

/-! # The multiplying warp: a step, whichever lanes are elected

Written by `scripts/multiplying.py`. -/

namespace Lachesis.Gemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

abbrev mHead0 (k : KLaunch) (p v g y : Nat) : Regs :=
  [(13, (K k)), (24, 0), (25, 1), (215, 11), (216, 3), (700, p), (705, 4611756662049540224), (710, 4611756662049548416), (715, (steps k)), (716, 0), (717, 67712), (719, 75904), (721, (steps k)), (722, (1 - v / 4 % 2)), (723, (v % 4)), (724, (v % 2)), (725, (v / 2 % 2)), (726, (g % 8)), (727, (g / 8 % 2)), (728, (y % 2 ^ 32))]

abbrev mHead1 (k : KLaunch) (p v g y : Nat) : Regs :=
  [(13, (K k)), (24, 1), (25, 0), (215, 10), (216, 3), (700, p), (705, 4611756662049540224), (710, 4611756662049548416), (715, (steps k)), (716, 0), (717, 67712), (719, 75904), (721, (steps k)), (722, (1 - v / 4 % 2)), (723, (v % 4)), (724, (v % 2)), (725, (v / 2 % 2)), (726, (g % 8)), (727, (g / 8 % 2)), (728, (y % 2 ^ 32))]

abbrev mHead2 (k : KLaunch) (p v g y : Nat) : Regs :=
  [(13, (K k)), (24, 0), (25, 3), (215, 14), (216, 12), (700, p), (705, 4611756662049540224), (710, 4611756662049548416), (715, (steps k)), (716, 0), (717, 67712), (719, 75904), (721, (steps k)), (722, (1 - v / 4 % 2)), (723, (v % 4)), (724, (v % 2)), (725, (v / 2 % 2)), (726, (g % 8)), (727, (g / 8 % 2)), (728, (y % 2 ^ 32))]

abbrev mHead3 (k : KLaunch) (p v g y : Nat) : Regs :=
  [(13, (K k)), (24, 1), (25, 2), (215, 10), (216, 12), (700, p), (705, 4611756662049540224), (710, 4611756662049548416), (715, (steps k)), (716, 0), (717, 67712), (719, 75904), (721, (steps k)), (722, (1 - v / 4 % 2)), (723, (v % 4)), (724, (v % 2)), (725, (v / 2 % 2)), (726, (g % 8)), (727, (g / 8 % 2)), (728, (y % 2 ^ 32))]

abbrev mFull0 (t : Thread k) (a : Nat → Nat) (p v g y : Nat) : Regs :=
  [(13, (K k)), (24, 0), (25, 1), (215, 11), (216, 3), (700, p), (705, 4611756662049540224), (710, 4611756662049548416), (715, (steps k)), (716, 0), (717, 67712), (719, 75904), (721, (steps k)), (722, (1 - v / 4 % 2)), (723, (v % 4)), (725, (v / 2 % 2)), (726, (g % 8)), (727, (g / 8 % 2)), (740, (ind (more (a v) = true))), (748, (v % 2 + 1)), (754, (adr (rk k t.1) (8 * (v % 4)))), (758, ((y + steps k) % 2 ^ 32))]


abbrev mStep0 (t : Thread k) (a : Nat → Nat) (p v g j y : Nat) : Regs :=
  [(13, (K k)), (24, 0), (25, 1), (215, 11), (216, 3), (700, p), (705, 4611756662049540224), (710, 4611756662049548416), (715, (steps k)), (716, 0), (717, 67712), (719, 75904), (721, (steps k)), (722, (1 - v / 4 % 2)), (723, (v % 4)), (725, (v / 2 % 2)), (727, (g / 8 % 2)), (728, ((y + j) % 2 ^ 32)), (740, (ind (more (a v) = true))), (748, (v % 2 + 1)), (751, (((p + 128 * (v % 4)) % 2 ^ 32))), (754, (adr (rk k t.1) (8 * (v % 4)))), (758, ((y + steps k) % 2 ^ 32)), (759, (ind (j ≠ 0))), (760, (steps k - j)), (761, (g % 8)), (762, 0)]

/-- A step of the products. -/
theorem mul_step0 (h : Setup k d) (hr : rk k t.1 = 0) {v g j y : Nat} {f : Bool} (hj : j < steps k) {F : List Entry}
    (cont : ∀ f : Bool, if j + 1 = steps k then Go k d t a n 1012 (m + 5) 2 { q with fl := f } (mFull0 t a q.ptr v (g + 1) y) F
      else Go k d t a n 904 (m + 5) 2 { q with fl := f } (mStep0 t a q.ptr v (g + 1) (j + 1) y) F) :
    Go k d t a (n + 108) 904 m 2 { q with fl := f } (mStep0 t a q.ptr v g j y) (mul1 k t.1 v j g m ++ F) := by
  have t5 (u z : Nat) :=
    let c := cont (u != 0)
    show Go k d t a (n + 11) 1001 _ _ { q with fl := u != 0 } _ _ from
    dite (j + 1 = steps k) (fun hl => dite (u = 0) (fun hu => (mul_c001 (g := g) (z := z) h hl hu (by simp [hu]) (by rw [ite_eq_left hl] at c; exact c)).mono (by omega)) (fun hu => (mul_c011 (g := g) (z := z) h hl hu (by simpa using hu) (by rw [ite_eq_left hl] at c; exact c)).mono (by omega)))
      (fun hl => dite (u = 0) (fun hu => (mul_c000 (g := g) (z := z) h (by omega) hu (by simp [hu]) (by rw [ite_eq_right hl] at c; exact c)).mono (by omega)) (fun hu => (mul_c010 (g := g) (z := z) h (by omega) hu (by simpa using hu) (by rw [ite_eq_right hl] at c; exact c)).mono (by omega)))
  have t4 (u z : Nat) :=
    show Go k d t a (n + 30) 982 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b30 (q := { q with fl := u != 0 }) (n := n + 11) (g := g) (z := z) h hj hu (by simp [hu]) t5).mono (by omega)) (fun hu => (mul_b31 (q := { q with fl := u != 0 }) (n := n + 11) (g := g) (z := z) h hj hu (by simpa using hu) t5).mono (by omega))
  have t3 (u z : Nat) :=
    show Go k d t a (n + 51) 961 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b20 (q := { q with fl := u != 0 }) (n := n + 30) (g := g) (z := z) h hj hu (by simp [hu]) t4).mono (by omega)) (fun hu => (mul_b21 (q := { q with fl := u != 0 }) (n := n + 30) (g := g) (z := z) h hj hu (by simpa using hu) t4).mono (by omega))
  have t2 (u z : Nat) :=
    show Go k d t a (n + 70) 942 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b10 (q := { q with fl := u != 0 }) (n := n + 51) (g := g) (z := z) h hj hu (by simp [hu]) t3).mono (by omega)) (fun hu => (mul_b11 (q := { q with fl := u != 0 }) (n := n + 51) (g := g) (z := z) h hj hu (by simpa using hu) t3).mono (by omega))
  have t1 (u z : Nat) :=
    show Go k d t a (n + 86) 926 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b00 (q := { q with fl := u != 0 }) (n := n + 70) (g := g) (z := z) h hj hu (by simp [hu]) t2).mono (by omega)) (fun hu => (mul_b01 (q := { q with fl := u != 0 }) (n := n + 70) (g := g) (z := z) h hj hu (by simpa using hu) t2).mono (by omega))
  have e1 : mul1 k t.1 v j g m = [⟨v + 1, j + 1, 909, m, .wait (fullAt (g % 8)) (odd (g / 8 + 1)) .acquire .cta, false⟩, ⟨v + 1, j + 1, 910, m, .fence .tcAfter, false⟩, ⟨v + 1, j + 1, 925, m, .elect, false⟩, ⟨v + 1, j + 1, 937, m + 1, .mma (g % 8) (v % 4) (decide (j ≠ 0)) 0, true⟩, ⟨v + 1, j + 1, 941, m + 1, .elect, false⟩, ⟨v + 1, j + 1, 956, m + 2, .mma (g % 8) (v % 4) true 1, true⟩, ⟨v + 1, j + 1, 960, m + 2, .elect, false⟩, ⟨v + 1, j + 1, 975, m + 3, .mma (g % 8) (v % 4) true 2, true⟩, ⟨v + 1, j + 1, 981, m + 3, .elect, false⟩, ⟨v + 1, j + 1, 994, m + 4, .mma (g % 8) (v % 4) true 3, true⟩, ⟨v + 1, j + 1, 995, m + 4, .fence (.thread .release .cta), false⟩, ⟨v + 1, j + 1, 996, m + 4, .fence (.restricted (.sharedCta false)), false⟩, ⟨v + 1, j + 1, 1000, m + 4, .elect, false⟩, ⟨v + 1, j + 1, 1006, m + 5, .commit (emptyAt (g % 8)) [0, 1, 3], true⟩] := by
    unfold mul1; simp only [fillers, hr, show (0 : Nat) = 0 by decide, ite_true]
  rw [e1]
  exact mul_a (q := { q with fl := f }) h hj t1

abbrev mFull2 (t : Thread k) (a : Nat → Nat) (p v g y : Nat) : Regs :=
  [(13, (K k)), (24, 0), (25, 3), (215, 14), (216, 12), (700, p), (705, 4611756662049540224), (710, 4611756662049548416), (715, (steps k)), (716, 0), (717, 67712), (719, 75904), (721, (steps k)), (722, (1 - v / 4 % 2)), (723, (v % 4)), (725, (v / 2 % 2)), (726, (g % 8)), (727, (g / 8 % 2)), (740, (ind (more (a v) = true))), (748, (v % 2 + 1)), (754, (adr (rk k t.1) (8 * (v % 4)))), (758, ((y + steps k) % 2 ^ 32))]


abbrev mStep2 (t : Thread k) (a : Nat → Nat) (p v g j y : Nat) : Regs :=
  [(13, (K k)), (24, 0), (25, 3), (215, 14), (216, 12), (700, p), (705, 4611756662049540224), (710, 4611756662049548416), (715, (steps k)), (716, 0), (717, 67712), (719, 75904), (721, (steps k)), (722, (1 - v / 4 % 2)), (723, (v % 4)), (725, (v / 2 % 2)), (727, (g / 8 % 2)), (728, ((y + j) % 2 ^ 32)), (740, (ind (more (a v) = true))), (748, (v % 2 + 1)), (751, (((p + 128 * (v % 4)) % 2 ^ 32))), (754, (adr (rk k t.1) (8 * (v % 4)))), (758, ((y + steps k) % 2 ^ 32)), (759, (ind (j ≠ 0))), (760, (steps k - j)), (761, (g % 8)), (762, 0)]

/-- A step of the products. -/
theorem mul_step2 (h : Setup k d) (hr : rk k t.1 = 2) {v g j y : Nat} {f : Bool} (hj : j < steps k) {F : List Entry}
    (cont : ∀ f : Bool, if j + 1 = steps k then Go k d t a n 1012 (m + 5) 2 { q with fl := f } (mFull2 t a q.ptr v (g + 1) y) F
      else Go k d t a n 904 (m + 5) 2 { q with fl := f } (mStep2 t a q.ptr v (g + 1) (j + 1) y) F) :
    Go k d t a (n + 108) 904 m 2 { q with fl := f } (mStep2 t a q.ptr v g j y) (mul1 k t.1 v j g m ++ F) := by
  have t5 (u z : Nat) :=
    let c := cont (u != 0)
    show Go k d t a (n + 11) 1001 _ _ { q with fl := u != 0 } _ _ from
    dite (j + 1 = steps k) (fun hl => dite (u = 0) (fun hu => (mul_c201 (g := g) (z := z) h hl hu (by simp [hu]) (by rw [ite_eq_left hl] at c; exact c)).mono (by omega)) (fun hu => (mul_c211 (g := g) (z := z) h hl hu (by simpa using hu) (by rw [ite_eq_left hl] at c; exact c)).mono (by omega)))
      (fun hl => dite (u = 0) (fun hu => (mul_c200 (g := g) (z := z) h (by omega) hu (by simp [hu]) (by rw [ite_eq_right hl] at c; exact c)).mono (by omega)) (fun hu => (mul_c210 (g := g) (z := z) h (by omega) hu (by simpa using hu) (by rw [ite_eq_right hl] at c; exact c)).mono (by omega)))
  have t4 (u z : Nat) :=
    show Go k d t a (n + 30) 982 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b30 (q := { q with fl := u != 0 }) (n := n + 11) (g := g) (z := z) h hj hu (by simp [hu]) t5).mono (by omega)) (fun hu => (mul_b31 (q := { q with fl := u != 0 }) (n := n + 11) (g := g) (z := z) h hj hu (by simpa using hu) t5).mono (by omega))
  have t3 (u z : Nat) :=
    show Go k d t a (n + 51) 961 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b20 (q := { q with fl := u != 0 }) (n := n + 30) (g := g) (z := z) h hj hu (by simp [hu]) t4).mono (by omega)) (fun hu => (mul_b21 (q := { q with fl := u != 0 }) (n := n + 30) (g := g) (z := z) h hj hu (by simpa using hu) t4).mono (by omega))
  have t2 (u z : Nat) :=
    show Go k d t a (n + 70) 942 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b10 (q := { q with fl := u != 0 }) (n := n + 51) (g := g) (z := z) h hj hu (by simp [hu]) t3).mono (by omega)) (fun hu => (mul_b11 (q := { q with fl := u != 0 }) (n := n + 51) (g := g) (z := z) h hj hu (by simpa using hu) t3).mono (by omega))
  have t1 (u z : Nat) :=
    show Go k d t a (n + 86) 926 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b00 (q := { q with fl := u != 0 }) (n := n + 70) (g := g) (z := z) h hj hu (by simp [hu]) t2).mono (by omega)) (fun hu => (mul_b01 (q := { q with fl := u != 0 }) (n := n + 70) (g := g) (z := z) h hj hu (by simpa using hu) t2).mono (by omega))
  have e1 : mul1 k t.1 v j g m = [⟨v + 1, j + 1, 909, m, .wait (fullAt (g % 8)) (odd (g / 8 + 1)) .acquire .cta, false⟩, ⟨v + 1, j + 1, 910, m, .fence .tcAfter, false⟩, ⟨v + 1, j + 1, 925, m, .elect, false⟩, ⟨v + 1, j + 1, 937, m + 1, .mma (g % 8) (v % 4) (decide (j ≠ 0)) 0, true⟩, ⟨v + 1, j + 1, 941, m + 1, .elect, false⟩, ⟨v + 1, j + 1, 956, m + 2, .mma (g % 8) (v % 4) true 1, true⟩, ⟨v + 1, j + 1, 960, m + 2, .elect, false⟩, ⟨v + 1, j + 1, 975, m + 3, .mma (g % 8) (v % 4) true 2, true⟩, ⟨v + 1, j + 1, 981, m + 3, .elect, false⟩, ⟨v + 1, j + 1, 994, m + 4, .mma (g % 8) (v % 4) true 3, true⟩, ⟨v + 1, j + 1, 995, m + 4, .fence (.thread .release .cta), false⟩, ⟨v + 1, j + 1, 996, m + 4, .fence (.restricted (.sharedCta false)), false⟩, ⟨v + 1, j + 1, 1000, m + 4, .elect, false⟩, ⟨v + 1, j + 1, 1006, m + 5, .commit (emptyAt (g % 8)) [1, 2, 3], true⟩] := by
    unfold mul1; simp only [fillers, hr, show ¬(2 : Nat) = 0 by decide, ite_false]
  rw [e1]
  exact mul_a (q := { q with fl := f }) h hj t1

end
end Lachesis.Gemm
