import Kernels.GemmListener.MultLines

/-! # The multiplying warp: a step, whichever lanes are elected

Written by `scripts/multiplying.py`. -/

namespace Lachesis.GemmListener
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

abbrev mHead0 (k : KLaunch) (p v g y : Nat) : Regs :=
  [(13, (K k)), (24, 0), (25, 1), (200, 15), (201, 3), (691, p), (696, 4611756662049540224), (701, 4611756662049548416), (706, (steps k)), (707, 67712), (709, 75904), (711, (steps k)), (712, (1 - v / 4 % 2)), (713, (v % 4)), (714, (v % 2)), (715, (v / 2 % 2)), (716, (g % 8)), (717, (g / 8 % 2)), (718, (y % 2 ^ 32))]

abbrev mHead1 (k : KLaunch) (p v g y : Nat) : Regs :=
  [(13, (K k)), (24, 1), (25, 0), (200, 15), (201, 3), (691, p), (696, 4611756662049540224), (701, 4611756662049548416), (706, (steps k)), (707, 67712), (709, 75904), (711, (steps k)), (712, (1 - v / 4 % 2)), (713, (v % 4)), (714, (v % 2)), (715, (v / 2 % 2)), (716, (g % 8)), (717, (g / 8 % 2)), (718, (y % 2 ^ 32))]

abbrev mHead2 (k : KLaunch) (p v g y : Nat) : Regs :=
  [(13, (K k)), (24, 0), (25, 3), (200, 15), (201, 12), (691, p), (696, 4611756662049540224), (701, 4611756662049548416), (706, (steps k)), (707, 67712), (709, 75904), (711, (steps k)), (712, (1 - v / 4 % 2)), (713, (v % 4)), (714, (v % 2)), (715, (v / 2 % 2)), (716, (g % 8)), (717, (g / 8 % 2)), (718, (y % 2 ^ 32))]

abbrev mHead3 (k : KLaunch) (p v g y : Nat) : Regs :=
  [(13, (K k)), (24, 1), (25, 2), (200, 15), (201, 12), (691, p), (696, 4611756662049540224), (701, 4611756662049548416), (706, (steps k)), (707, 67712), (709, 75904), (711, (steps k)), (712, (1 - v / 4 % 2)), (713, (v % 4)), (714, (v % 2)), (715, (v / 2 % 2)), (716, (g % 8)), (717, (g / 8 % 2)), (718, (y % 2 ^ 32))]

abbrev mFull0 (t : Thread k) (a : Nat → Nat) (p v g y : Nat) : Regs :=
  [(13, (K k)), (24, 0), (25, 1), (200, 15), (201, 3), (691, p), (696, 4611756662049540224), (701, 4611756662049548416), (706, (steps k)), (707, 67712), (709, 75904), (711, (steps k)), (712, (1 - v / 4 % 2)), (713, (v % 4)), (715, (v / 2 % 2)), (716, (g % 8)), (717, (g / 8 % 2)), (730, (ind (more (a v) = true))), (738, (v % 2 + 1)), (750, (adr (rk k t.1) (8 * (v % 4)))), (754, ((y + steps k) % 2 ^ 32))]


abbrev mStep0 (t : Thread k) (a : Nat → Nat) (p v g j y : Nat) : Regs :=
  [(13, (K k)), (24, 0), (25, 1), (200, 15), (201, 3), (691, p), (696, 4611756662049540224), (701, 4611756662049548416), (706, (steps k)), (707, 67712), (709, 75904), (711, (steps k)), (712, (1 - v / 4 % 2)), (713, (v % 4)), (715, (v / 2 % 2)), (717, (g / 8 % 2)), (718, ((y + j) % 2 ^ 32)), (730, (ind (more (a v) = true))), (738, (v % 2 + 1)), (741, (((p + 128 * (v % 4)) % 2 ^ 32))), (750, (adr (rk k t.1) (8 * (v % 4)))), (754, ((y + steps k) % 2 ^ 32)), (755, (ind (j ≠ 0))), (756, (steps k - j)), (757, (g % 8))]

/-- A step of the products. -/
theorem mul_step0 (h : Setup k d) {v g j y : Nat} {f : Bool} (hj : j < steps k) {F : List Entry}
    (cont : ∀ f : Bool, if j + 1 = steps k then Go k d t a n 1011 (m + 5) 2 { q with fl := f } (mFull0 t a q.ptr v (g + 1) y) F
      else Go k d t a n 897 (m + 5) 2 { q with fl := f } (mStep0 t a q.ptr v (g + 1) (j + 1) y) F) :
    Go k d t a (n + 114) 897 m 2 { q with fl := f } (mStep0 t a q.ptr v g j y) (mul1 k v j g m ++ F) := by
  have t5 (u z : Nat) :=
    let c := cont (u != 0)
    show Go k d t a (n + 11) 1000 _ _ { q with fl := u != 0 } _ _ from
    dite (j + 1 = steps k) (fun hl => dite (u = 0) (fun hu => (mul_c01 (g := g) (z := z) h hl hu (by simp [hu]) (by rw [ite_eq_left hl] at c; exact c)).mono (by omega)) (fun hu => (mul_c11 (g := g) (z := z) h hl hu (by simpa using hu) (by rw [ite_eq_left hl] at c; exact c)).mono (by omega)))
      (fun hl => dite (u = 0) (fun hu => (mul_c00 (g := g) (z := z) h (by omega) hu (by simp [hu]) (by rw [ite_eq_right hl] at c; exact c)).mono (by omega)) (fun hu => (mul_c10 (g := g) (z := z) h (by omega) hu (by simpa using hu) (by rw [ite_eq_right hl] at c; exact c)).mono (by omega)))
  have t4 (u z : Nat) :=
    show Go k d t a (n + 28) 983 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b30 (q := { q with fl := u != 0 }) (n := n + 11) (g := g) (z := z) h hj hu (by simp [hu]) t5).mono (by omega)) (fun hu => (mul_b31 (q := { q with fl := u != 0 }) (n := n + 11) (g := g) (z := z) h hj hu (by simpa using hu) t5).mono (by omega))
  have t3 (u z : Nat) :=
    show Go k d t a (n + 49) 962 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b20 (q := { q with fl := u != 0 }) (n := n + 28) (g := g) (z := z) h hj hu (by simp [hu]) t4).mono (by omega)) (fun hu => (mul_b21 (q := { q with fl := u != 0 }) (n := n + 28) (g := g) (z := z) h hj hu (by simpa using hu) t4).mono (by omega))
  have t2 (u z : Nat) :=
    show Go k d t a (n + 68) 943 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b10 (q := { q with fl := u != 0 }) (n := n + 49) (g := g) (z := z) h hj hu (by simp [hu]) t3).mono (by omega)) (fun hu => (mul_b11 (q := { q with fl := u != 0 }) (n := n + 49) (g := g) (z := z) h hj hu (by simpa using hu) t3).mono (by omega))
  have t1 (u z : Nat) :=
    show Go k d t a (n + 84) 927 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b00 (q := { q with fl := u != 0 }) (n := n + 68) (g := g) (z := z) h hj hu (by simp [hu]) t2).mono (by omega)) (fun hu => (mul_b01 (q := { q with fl := u != 0 }) (n := n + 68) (g := g) (z := z) h hj hu (by simpa using hu) t2).mono (by omega))
  have e1 : mul1 k v j g m = [⟨v + 1, j + 1, 901, m, .wait (fullAt (g % 8)) (odd (g / 8 + 1)) .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 902, m, .fence (.restricted (.sharedCluster false)), false⟩, ⟨v + 1, j + 1, 903, m, .wait (fullAt (g % 8)) (odd (g / 8 + 1)) .acquire .cta, false⟩, ⟨v + 1, j + 1, 904, m, .fence (.restricted (.sharedCta false)), false⟩, ⟨v + 1, j + 1, 905, m, .fence .tcAfter, false⟩] ++ (if j + 1 ≠ steps k then [⟨v + 1, j + 1, 917, m, .query (fullAt ((g + 1) % 8)) (odd ((g + 1) / 8 + 1)) .cta, false⟩] else []) ++ [⟨v + 1, j + 1, 926, m, .elect, false⟩, ⟨v + 1, j + 1, 938, m + 1, .mma (g % 8) (v % 4) (decide (j ≠ 0)) 0, true⟩, ⟨v + 1, j + 1, 942, m + 1, .elect, false⟩, ⟨v + 1, j + 1, 957, m + 2, .mma (g % 8) (v % 4) true 1, true⟩, ⟨v + 1, j + 1, 961, m + 2, .elect, false⟩, ⟨v + 1, j + 1, 976, m + 3, .mma (g % 8) (v % 4) true 2, true⟩, ⟨v + 1, j + 1, 982, m + 3, .elect, false⟩, ⟨v + 1, j + 1, 995, m + 4, .mma (g % 8) (v % 4) true 3, true⟩, ⟨v + 1, j + 1, 999, m + 4, .elect, false⟩, ⟨v + 1, j + 1, 1005, m + 5, .commit (emptyAt (g % 8)) [0, 1, 2, 3], true⟩] := rfl
  rw [e1]
  by_cases hl : j + 1 = steps k
  · rw [ite_eq_right (not_not.2 hl)]; exact (mul_a1 (q := { q with fl := f }) h hj hl t1).mono (by omega)
  · rw [ite_eq_left hl]; exact (mul_a0 (q := { q with fl := f }) h hj hl t1).mono (by omega)

abbrev mFull2 (t : Thread k) (a : Nat → Nat) (p v g y : Nat) : Regs :=
  [(13, (K k)), (24, 0), (25, 3), (200, 15), (201, 12), (691, p), (696, 4611756662049540224), (701, 4611756662049548416), (706, (steps k)), (707, 67712), (709, 75904), (711, (steps k)), (712, (1 - v / 4 % 2)), (713, (v % 4)), (715, (v / 2 % 2)), (716, (g % 8)), (717, (g / 8 % 2)), (730, (ind (more (a v) = true))), (738, (v % 2 + 1)), (750, (adr (rk k t.1) (8 * (v % 4)))), (754, ((y + steps k) % 2 ^ 32))]


abbrev mStep2 (t : Thread k) (a : Nat → Nat) (p v g j y : Nat) : Regs :=
  [(13, (K k)), (24, 0), (25, 3), (200, 15), (201, 12), (691, p), (696, 4611756662049540224), (701, 4611756662049548416), (706, (steps k)), (707, 67712), (709, 75904), (711, (steps k)), (712, (1 - v / 4 % 2)), (713, (v % 4)), (715, (v / 2 % 2)), (717, (g / 8 % 2)), (718, ((y + j) % 2 ^ 32)), (730, (ind (more (a v) = true))), (738, (v % 2 + 1)), (741, (((p + 128 * (v % 4)) % 2 ^ 32))), (750, (adr (rk k t.1) (8 * (v % 4)))), (754, ((y + steps k) % 2 ^ 32)), (755, (ind (j ≠ 0))), (756, (steps k - j)), (757, (g % 8))]

/-- A step of the products. -/
theorem mul_step2 (h : Setup k d) {v g j y : Nat} {f : Bool} (hj : j < steps k) {F : List Entry}
    (cont : ∀ f : Bool, if j + 1 = steps k then Go k d t a n 1011 (m + 5) 2 { q with fl := f } (mFull2 t a q.ptr v (g + 1) y) F
      else Go k d t a n 897 (m + 5) 2 { q with fl := f } (mStep2 t a q.ptr v (g + 1) (j + 1) y) F) :
    Go k d t a (n + 114) 897 m 2 { q with fl := f } (mStep2 t a q.ptr v g j y) (mul1 k v j g m ++ F) := by
  have t5 (u z : Nat) :=
    let c := cont (u != 0)
    show Go k d t a (n + 11) 1000 _ _ { q with fl := u != 0 } _ _ from
    dite (j + 1 = steps k) (fun hl => dite (u = 0) (fun hu => (mul_c01 (g := g) (z := z) h hl hu (by simp [hu]) (by rw [ite_eq_left hl] at c; exact c)).mono (by omega)) (fun hu => (mul_c11 (g := g) (z := z) h hl hu (by simpa using hu) (by rw [ite_eq_left hl] at c; exact c)).mono (by omega)))
      (fun hl => dite (u = 0) (fun hu => (mul_c00 (g := g) (z := z) h (by omega) hu (by simp [hu]) (by rw [ite_eq_right hl] at c; exact c)).mono (by omega)) (fun hu => (mul_c10 (g := g) (z := z) h (by omega) hu (by simpa using hu) (by rw [ite_eq_right hl] at c; exact c)).mono (by omega)))
  have t4 (u z : Nat) :=
    show Go k d t a (n + 28) 983 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b30 (q := { q with fl := u != 0 }) (n := n + 11) (g := g) (z := z) h hj hu (by simp [hu]) t5).mono (by omega)) (fun hu => (mul_b31 (q := { q with fl := u != 0 }) (n := n + 11) (g := g) (z := z) h hj hu (by simpa using hu) t5).mono (by omega))
  have t3 (u z : Nat) :=
    show Go k d t a (n + 49) 962 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b20 (q := { q with fl := u != 0 }) (n := n + 28) (g := g) (z := z) h hj hu (by simp [hu]) t4).mono (by omega)) (fun hu => (mul_b21 (q := { q with fl := u != 0 }) (n := n + 28) (g := g) (z := z) h hj hu (by simpa using hu) t4).mono (by omega))
  have t2 (u z : Nat) :=
    show Go k d t a (n + 68) 943 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b10 (q := { q with fl := u != 0 }) (n := n + 49) (g := g) (z := z) h hj hu (by simp [hu]) t3).mono (by omega)) (fun hu => (mul_b11 (q := { q with fl := u != 0 }) (n := n + 49) (g := g) (z := z) h hj hu (by simpa using hu) t3).mono (by omega))
  have t1 (u z : Nat) :=
    show Go k d t a (n + 84) 927 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b00 (q := { q with fl := u != 0 }) (n := n + 68) (g := g) (z := z) h hj hu (by simp [hu]) t2).mono (by omega)) (fun hu => (mul_b01 (q := { q with fl := u != 0 }) (n := n + 68) (g := g) (z := z) h hj hu (by simpa using hu) t2).mono (by omega))
  have e1 : mul1 k v j g m = [⟨v + 1, j + 1, 901, m, .wait (fullAt (g % 8)) (odd (g / 8 + 1)) .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 902, m, .fence (.restricted (.sharedCluster false)), false⟩, ⟨v + 1, j + 1, 903, m, .wait (fullAt (g % 8)) (odd (g / 8 + 1)) .acquire .cta, false⟩, ⟨v + 1, j + 1, 904, m, .fence (.restricted (.sharedCta false)), false⟩, ⟨v + 1, j + 1, 905, m, .fence .tcAfter, false⟩] ++ (if j + 1 ≠ steps k then [⟨v + 1, j + 1, 917, m, .query (fullAt ((g + 1) % 8)) (odd ((g + 1) / 8 + 1)) .cta, false⟩] else []) ++ [⟨v + 1, j + 1, 926, m, .elect, false⟩, ⟨v + 1, j + 1, 938, m + 1, .mma (g % 8) (v % 4) (decide (j ≠ 0)) 0, true⟩, ⟨v + 1, j + 1, 942, m + 1, .elect, false⟩, ⟨v + 1, j + 1, 957, m + 2, .mma (g % 8) (v % 4) true 1, true⟩, ⟨v + 1, j + 1, 961, m + 2, .elect, false⟩, ⟨v + 1, j + 1, 976, m + 3, .mma (g % 8) (v % 4) true 2, true⟩, ⟨v + 1, j + 1, 982, m + 3, .elect, false⟩, ⟨v + 1, j + 1, 995, m + 4, .mma (g % 8) (v % 4) true 3, true⟩, ⟨v + 1, j + 1, 999, m + 4, .elect, false⟩, ⟨v + 1, j + 1, 1005, m + 5, .commit (emptyAt (g % 8)) [0, 1, 2, 3], true⟩] := rfl
  rw [e1]
  by_cases hl : j + 1 = steps k
  · rw [ite_eq_right (not_not.2 hl)]; exact (mul_a1 (q := { q with fl := f }) h hj hl t1).mono (by omega)
  · rw [ite_eq_left hl]; exact (mul_a0 (q := { q with fl := f }) h hj hl t1).mono (by omega)

end
end Lachesis.GemmListener
