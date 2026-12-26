import Kernels.GemmListener.MultLines

/-! # The multiplying warp: a step, whichever lanes are elected

Written by `scripts/multiplying.py`. -/

namespace Lachesis.GemmListener
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

abbrev mHead0 (k : KLaunch) (p v g y : Nat) : Regs :=
  [(13, (K k)), (24, 0), (25, 1), (197, 15), (198, 3), (664, p), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, (steps k)), (685, (1 - v / 4 % 2)), (686, (v % 4)), (687, (v % 2)), (688, (v / 2 % 2)), (689, (g % 8)), (690, (g / 8 % 2)), (691, (y % 2 ^ 32))]

abbrev mHead1 (k : KLaunch) (p v g y : Nat) : Regs :=
  [(13, (K k)), (24, 1), (25, 0), (197, 15), (198, 3), (664, p), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, (steps k)), (685, (1 - v / 4 % 2)), (686, (v % 4)), (687, (v % 2)), (688, (v / 2 % 2)), (689, (g % 8)), (690, (g / 8 % 2)), (691, (y % 2 ^ 32))]

abbrev mHead2 (k : KLaunch) (p v g y : Nat) : Regs :=
  [(13, (K k)), (24, 0), (25, 3), (197, 15), (198, 12), (664, p), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, (steps k)), (685, (1 - v / 4 % 2)), (686, (v % 4)), (687, (v % 2)), (688, (v / 2 % 2)), (689, (g % 8)), (690, (g / 8 % 2)), (691, (y % 2 ^ 32))]

abbrev mHead3 (k : KLaunch) (p v g y : Nat) : Regs :=
  [(13, (K k)), (24, 1), (25, 2), (197, 15), (198, 12), (664, p), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, (steps k)), (685, (1 - v / 4 % 2)), (686, (v % 4)), (687, (v % 2)), (688, (v / 2 % 2)), (689, (g % 8)), (690, (g / 8 % 2)), (691, (y % 2 ^ 32))]

abbrev mFull0 (t : Thread k) (a : Nat → Nat) (p v g y : Nat) : Regs :=
  [(13, (K k)), (24, 0), (25, 1), (197, 15), (198, 3), (664, p), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, (steps k)), (685, (1 - v / 4 % 2)), (686, (v % 4)), (688, (v / 2 % 2)), (689, (g % 8)), (690, (g / 8 % 2)), (703, (ind (more (a v) = true))), (711, (v % 2 + 1)), (717, (adr (rk k t.1) (8 * (v % 4)))), (721, ((y + steps k) % 2 ^ 32))]


abbrev mStep0 (t : Thread k) (a : Nat → Nat) (p v g j y : Nat) : Regs :=
  [(13, (K k)), (24, 0), (25, 1), (197, 15), (198, 3), (664, p), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, (steps k)), (685, (1 - v / 4 % 2)), (686, (v % 4)), (688, (v / 2 % 2)), (690, (g / 8 % 2)), (691, ((y + j) % 2 ^ 32)), (703, (ind (more (a v) = true))), (711, (v % 2 + 1)), (714, (((p + 128 * (v % 4)) % 2 ^ 32))), (717, (adr (rk k t.1) (8 * (v % 4)))), (721, ((y + steps k) % 2 ^ 32)), (722, (ind (j ≠ 0))), (723, (g % 8))]

/-- A step of the products. -/
theorem mul_step0 (h : Setup k d) {v g j y : Nat} {f : Bool} (hj : j < steps k) {F : List Entry}
    (cont : ∀ f : Bool, if j + 1 = steps k then Go k d t a n 966 (m + 5) 2 { q with fl := f } (mFull0 t a q.ptr v (g + 1) y) F
      else Go k d t a n 862 (m + 5) 2 { q with fl := f } (mStep0 t a q.ptr v (g + 1) (j + 1) y) F) :
    Go k d t a (n + 104) 862 m 2 { q with fl := f } (mStep0 t a q.ptr v g j y) (mul1 v j g m ++ F) := by
  have t5 (u z : Nat) :=
    let c := cont (u != 0)
    show Go k d t a (n + 10) 956 _ _ { q with fl := u != 0 } _ _ from
    dite (j + 1 = steps k) (fun hl => dite (u = 0) (fun hu => (mul_c01 (g := g) (z := z) h hl hu (by simp [hu]) (by rw [ite_eq_left hl] at c; exact c)).mono (by omega)) (fun hu => (mul_c11 (g := g) (z := z) h hl hu (by simpa using hu) (by rw [ite_eq_left hl] at c; exact c)).mono (by omega)))
      (fun hl => dite (u = 0) (fun hu => (mul_c00 (g := g) (z := z) h (by omega) hu (by simp [hu]) (by rw [ite_eq_right hl] at c; exact c)).mono (by omega)) (fun hu => (mul_c10 (g := g) (z := z) h (by omega) hu (by simpa using hu) (by rw [ite_eq_right hl] at c; exact c)).mono (by omega)))
  have t4 (u z : Nat) :=
    show Go k d t a (n + 27) 939 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b30 (q := { q with fl := u != 0 }) (n := n + 10) (g := g) (z := z) h hj hu (by simp [hu]) t5).mono (by omega)) (fun hu => (mul_b31 (q := { q with fl := u != 0 }) (n := n + 10) (g := g) (z := z) h hj hu (by simpa using hu) t5).mono (by omega))
  have t3 (u z : Nat) :=
    show Go k d t a (n + 48) 918 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b20 (q := { q with fl := u != 0 }) (n := n + 27) (g := g) (z := z) h hj hu (by simp [hu]) t4).mono (by omega)) (fun hu => (mul_b21 (q := { q with fl := u != 0 }) (n := n + 27) (g := g) (z := z) h hj hu (by simpa using hu) t4).mono (by omega))
  have t2 (u z : Nat) :=
    show Go k d t a (n + 67) 899 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b10 (q := { q with fl := u != 0 }) (n := n + 48) (g := g) (z := z) h hj hu (by simp [hu]) t3).mono (by omega)) (fun hu => (mul_b11 (q := { q with fl := u != 0 }) (n := n + 48) (g := g) (z := z) h hj hu (by simpa using hu) t3).mono (by omega))
  have t1 (u z : Nat) :=
    show Go k d t a (n + 83) 883 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b00 (q := { q with fl := u != 0 }) (n := n + 67) (g := g) (z := z) h hj hu (by simp [hu]) t2).mono (by omega)) (fun hu => (mul_b01 (q := { q with fl := u != 0 }) (n := n + 67) (g := g) (z := z) h hj hu (by simpa using hu) t2).mono (by omega))
  have e1 : mul1 v j g m = [⟨v + 1, j + 1, 866, m, .wait (fullAt (g % 8)) (odd (g / 8 + 1)) .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 867, m, .fence (.restricted (.sharedCluster false)), false⟩, ⟨v + 1, j + 1, 868, m, .fence .tcAfter, false⟩, ⟨v + 1, j + 1, 882, m, .elect, false⟩, ⟨v + 1, j + 1, 894, m + 1, .mma (g % 8) (v % 4) (decide (j ≠ 0)) 0, true⟩, ⟨v + 1, j + 1, 898, m + 1, .elect, false⟩, ⟨v + 1, j + 1, 913, m + 2, .mma (g % 8) (v % 4) true 1, true⟩, ⟨v + 1, j + 1, 917, m + 2, .elect, false⟩, ⟨v + 1, j + 1, 932, m + 3, .mma (g % 8) (v % 4) true 2, true⟩, ⟨v + 1, j + 1, 938, m + 3, .elect, false⟩, ⟨v + 1, j + 1, 951, m + 4, .mma (g % 8) (v % 4) true 3, true⟩, ⟨v + 1, j + 1, 955, m + 4, .elect, false⟩, ⟨v + 1, j + 1, 961, m + 5, .commit (emptyAt (g % 8)) [0, 1, 2, 3], true⟩] := rfl
  rw [e1]
  exact mul_a (q := { q with fl := f }) h hj t1

abbrev mFull2 (t : Thread k) (a : Nat → Nat) (p v g y : Nat) : Regs :=
  [(13, (K k)), (24, 0), (25, 3), (197, 15), (198, 12), (664, p), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, (steps k)), (685, (1 - v / 4 % 2)), (686, (v % 4)), (688, (v / 2 % 2)), (689, (g % 8)), (690, (g / 8 % 2)), (703, (ind (more (a v) = true))), (711, (v % 2 + 1)), (717, (adr (rk k t.1) (8 * (v % 4)))), (721, ((y + steps k) % 2 ^ 32))]


abbrev mStep2 (t : Thread k) (a : Nat → Nat) (p v g j y : Nat) : Regs :=
  [(13, (K k)), (24, 0), (25, 3), (197, 15), (198, 12), (664, p), (669, 4611756662049540224), (674, 4611756662049548416), (680, 67712), (682, 75904), (684, (steps k)), (685, (1 - v / 4 % 2)), (686, (v % 4)), (688, (v / 2 % 2)), (690, (g / 8 % 2)), (691, ((y + j) % 2 ^ 32)), (703, (ind (more (a v) = true))), (711, (v % 2 + 1)), (714, (((p + 128 * (v % 4)) % 2 ^ 32))), (717, (adr (rk k t.1) (8 * (v % 4)))), (721, ((y + steps k) % 2 ^ 32)), (722, (ind (j ≠ 0))), (723, (g % 8))]

/-- A step of the products. -/
theorem mul_step2 (h : Setup k d) {v g j y : Nat} {f : Bool} (hj : j < steps k) {F : List Entry}
    (cont : ∀ f : Bool, if j + 1 = steps k then Go k d t a n 966 (m + 5) 2 { q with fl := f } (mFull2 t a q.ptr v (g + 1) y) F
      else Go k d t a n 862 (m + 5) 2 { q with fl := f } (mStep2 t a q.ptr v (g + 1) (j + 1) y) F) :
    Go k d t a (n + 104) 862 m 2 { q with fl := f } (mStep2 t a q.ptr v g j y) (mul1 v j g m ++ F) := by
  have t5 (u z : Nat) :=
    let c := cont (u != 0)
    show Go k d t a (n + 10) 956 _ _ { q with fl := u != 0 } _ _ from
    dite (j + 1 = steps k) (fun hl => dite (u = 0) (fun hu => (mul_c01 (g := g) (z := z) h hl hu (by simp [hu]) (by rw [ite_eq_left hl] at c; exact c)).mono (by omega)) (fun hu => (mul_c11 (g := g) (z := z) h hl hu (by simpa using hu) (by rw [ite_eq_left hl] at c; exact c)).mono (by omega)))
      (fun hl => dite (u = 0) (fun hu => (mul_c00 (g := g) (z := z) h (by omega) hu (by simp [hu]) (by rw [ite_eq_right hl] at c; exact c)).mono (by omega)) (fun hu => (mul_c10 (g := g) (z := z) h (by omega) hu (by simpa using hu) (by rw [ite_eq_right hl] at c; exact c)).mono (by omega)))
  have t4 (u z : Nat) :=
    show Go k d t a (n + 27) 939 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b30 (q := { q with fl := u != 0 }) (n := n + 10) (g := g) (z := z) h hj hu (by simp [hu]) t5).mono (by omega)) (fun hu => (mul_b31 (q := { q with fl := u != 0 }) (n := n + 10) (g := g) (z := z) h hj hu (by simpa using hu) t5).mono (by omega))
  have t3 (u z : Nat) :=
    show Go k d t a (n + 48) 918 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b20 (q := { q with fl := u != 0 }) (n := n + 27) (g := g) (z := z) h hj hu (by simp [hu]) t4).mono (by omega)) (fun hu => (mul_b21 (q := { q with fl := u != 0 }) (n := n + 27) (g := g) (z := z) h hj hu (by simpa using hu) t4).mono (by omega))
  have t2 (u z : Nat) :=
    show Go k d t a (n + 67) 899 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b10 (q := { q with fl := u != 0 }) (n := n + 48) (g := g) (z := z) h hj hu (by simp [hu]) t3).mono (by omega)) (fun hu => (mul_b11 (q := { q with fl := u != 0 }) (n := n + 48) (g := g) (z := z) h hj hu (by simpa using hu) t3).mono (by omega))
  have t1 (u z : Nat) :=
    show Go k d t a (n + 83) 883 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b00 (q := { q with fl := u != 0 }) (n := n + 67) (g := g) (z := z) h hj hu (by simp [hu]) t2).mono (by omega)) (fun hu => (mul_b01 (q := { q with fl := u != 0 }) (n := n + 67) (g := g) (z := z) h hj hu (by simpa using hu) t2).mono (by omega))
  have e1 : mul1 v j g m = [⟨v + 1, j + 1, 866, m, .wait (fullAt (g % 8)) (odd (g / 8 + 1)) .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 867, m, .fence (.restricted (.sharedCluster false)), false⟩, ⟨v + 1, j + 1, 868, m, .fence .tcAfter, false⟩, ⟨v + 1, j + 1, 882, m, .elect, false⟩, ⟨v + 1, j + 1, 894, m + 1, .mma (g % 8) (v % 4) (decide (j ≠ 0)) 0, true⟩, ⟨v + 1, j + 1, 898, m + 1, .elect, false⟩, ⟨v + 1, j + 1, 913, m + 2, .mma (g % 8) (v % 4) true 1, true⟩, ⟨v + 1, j + 1, 917, m + 2, .elect, false⟩, ⟨v + 1, j + 1, 932, m + 3, .mma (g % 8) (v % 4) true 2, true⟩, ⟨v + 1, j + 1, 938, m + 3, .elect, false⟩, ⟨v + 1, j + 1, 951, m + 4, .mma (g % 8) (v % 4) true 3, true⟩, ⟨v + 1, j + 1, 955, m + 4, .elect, false⟩, ⟨v + 1, j + 1, 961, m + 5, .commit (emptyAt (g % 8)) [0, 1, 2, 3], true⟩] := rfl
  rw [e1]
  exact mul_a (q := { q with fl := f }) h hj t1

end
end Lachesis.GemmListener
