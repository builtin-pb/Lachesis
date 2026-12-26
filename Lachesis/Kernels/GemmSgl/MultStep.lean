import Kernels.GemmSgl.MultLines

/-! # The multiplying warp: a step, whichever lanes are elected

Written by `scripts/multiplying.py`. -/

namespace Lachesis.GemmSgl
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

abbrev mHead0 (k : KLaunch) (p v g y : Nat) : Regs :=
  [(13, (K k)), (24, 0), (25, 1), (195, 15), (643, p), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, (steps k)), (671, 3), (672, (1 - v / 4 % 2)), (673, (g % 8)), (674, (v % 4)), (675, (v % 2)), (676, (v / 2 % 2)), (677, (g / 8 % 2)), (678, (y % 2 ^ 32))]

abbrev mHead1 (k : KLaunch) (p v g y : Nat) : Regs :=
  [(13, (K k)), (24, 1), (25, 0), (195, 15), (643, p), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, (steps k)), (671, 3), (672, (1 - v / 4 % 2)), (673, (g % 8)), (674, (v % 4)), (675, (v % 2)), (676, (v / 2 % 2)), (677, (g / 8 % 2)), (678, (y % 2 ^ 32))]

abbrev mHead2 (k : KLaunch) (p v g y : Nat) : Regs :=
  [(13, (K k)), (24, 0), (25, 3), (195, 15), (643, p), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, (steps k)), (671, 12), (672, (1 - v / 4 % 2)), (673, (g % 8)), (674, (v % 4)), (675, (v % 2)), (676, (v / 2 % 2)), (677, (g / 8 % 2)), (678, (y % 2 ^ 32))]

abbrev mHead3 (k : KLaunch) (p v g y : Nat) : Regs :=
  [(13, (K k)), (24, 1), (25, 2), (195, 15), (643, p), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, (steps k)), (671, 12), (672, (1 - v / 4 % 2)), (673, (g % 8)), (674, (v % 4)), (675, (v % 2)), (676, (v / 2 % 2)), (677, (g / 8 % 2)), (678, (y % 2 ^ 32))]

abbrev mFull0 (t : Thread k) (a : Nat → Nat) (p v g y : Nat) : Regs :=
  [(13, (K k)), (24, 0), (25, 1), (195, 15), (643, p), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, (steps k)), (671, 3), (672, (1 - v / 4 % 2)), (673, (g % 8)), (674, (v % 4)), (676, (v / 2 % 2)), (677, (g / 8 % 2)), (679, 0), (690, (ind (more (a v) = true))), (698, (v % 2 + 1)), (704, (adr (rk k t.1) (8 * (v % 4)))), (708, ((y + steps k) % 2 ^ 32))]


abbrev mStep0 (t : Thread k) (a : Nat → Nat) (p v g j y : Nat) : Regs :=
  [(13, (K k)), (24, 0), (25, 1), (195, 15), (643, p), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, (steps k)), (671, 3), (672, (1 - v / 4 % 2)), (674, (v % 4)), (676, (v / 2 % 2)), (677, (g / 8 % 2)), (678, ((y + j) % 2 ^ 32)), (679, 0), (690, (ind (more (a v) = true))), (698, (v % 2 + 1)), (701, (((p + 128 * (v % 4)) % 2 ^ 32))), (704, (adr (rk k t.1) (8 * (v % 4)))), (708, ((y + steps k) % 2 ^ 32)), (709, (ind (j ≠ 0))), (710, (g % 8))]

/-- A step of the products. -/
theorem mul_step0 (h : Setup k d) {v g j y : Nat} {f : Bool} (hj : j < steps k) {F : List Entry}
    (cont : ∀ f : Bool, if j + 1 = steps k then Go k d t a n 953 (m + 5) 2 { q with fl := f } (mFull0 t a q.ptr v (g + 1) y) F
      else Go k d t a n 849 (m + 5) 2 { q with fl := f } (mStep0 t a q.ptr v (g + 1) (j + 1) y) F) :
    Go k d t a (n + 104) 849 m 2 { q with fl := f } (mStep0 t a q.ptr v g j y) (mul1 v j g m ++ F) := by
  have t5 (u z : Nat) :=
    let c := cont (u != 0)
    show Go k d t a (n + 10) 943 _ _ { q with fl := u != 0 } _ _ from
    dite (j + 1 = steps k) (fun hl => dite (u = 0) (fun hu => (mul_c01 (g := g) (z := z) h hl hu (by simp [hu]) (by rw [ite_eq_left hl] at c; exact c)).mono (by omega)) (fun hu => (mul_c11 (g := g) (z := z) h hl hu (by simpa using hu) (by rw [ite_eq_left hl] at c; exact c)).mono (by omega)))
      (fun hl => dite (u = 0) (fun hu => (mul_c00 (g := g) (z := z) h (by omega) hu (by simp [hu]) (by rw [ite_eq_right hl] at c; exact c)).mono (by omega)) (fun hu => (mul_c10 (g := g) (z := z) h (by omega) hu (by simpa using hu) (by rw [ite_eq_right hl] at c; exact c)).mono (by omega)))
  have t4 (u z : Nat) :=
    show Go k d t a (n + 27) 926 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b30 (q := { q with fl := u != 0 }) (n := n + 10) (g := g) (z := z) h hj hu (by simp [hu]) t5).mono (by omega)) (fun hu => (mul_b31 (q := { q with fl := u != 0 }) (n := n + 10) (g := g) (z := z) h hj hu (by simpa using hu) t5).mono (by omega))
  have t3 (u z : Nat) :=
    show Go k d t a (n + 48) 905 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b20 (q := { q with fl := u != 0 }) (n := n + 27) (g := g) (z := z) h hj hu (by simp [hu]) t4).mono (by omega)) (fun hu => (mul_b21 (q := { q with fl := u != 0 }) (n := n + 27) (g := g) (z := z) h hj hu (by simpa using hu) t4).mono (by omega))
  have t2 (u z : Nat) :=
    show Go k d t a (n + 67) 886 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b10 (q := { q with fl := u != 0 }) (n := n + 48) (g := g) (z := z) h hj hu (by simp [hu]) t3).mono (by omega)) (fun hu => (mul_b11 (q := { q with fl := u != 0 }) (n := n + 48) (g := g) (z := z) h hj hu (by simpa using hu) t3).mono (by omega))
  have t1 (u z : Nat) :=
    show Go k d t a (n + 83) 870 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b00 (q := { q with fl := u != 0 }) (n := n + 67) (g := g) (z := z) h hj hu (by simp [hu]) t2).mono (by omega)) (fun hu => (mul_b01 (q := { q with fl := u != 0 }) (n := n + 67) (g := g) (z := z) h hj hu (by simpa using hu) t2).mono (by omega))
  have e1 : mul1 v j g m = [⟨v + 1, j + 1, 853, m, .wait (fullAt (g % 8)) (odd (g / 8 + 1)) .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 854, m, .fence (.restricted (.sharedCluster false)), false⟩, ⟨v + 1, j + 1, 855, m, .fence .tcAfter, false⟩, ⟨v + 1, j + 1, 869, m, .elect, false⟩, ⟨v + 1, j + 1, 881, m + 1, .mma (g % 8) (v % 4) (decide (j ≠ 0)) 0, true⟩, ⟨v + 1, j + 1, 885, m + 1, .elect, false⟩, ⟨v + 1, j + 1, 900, m + 2, .mma (g % 8) (v % 4) true 1, true⟩, ⟨v + 1, j + 1, 904, m + 2, .elect, false⟩, ⟨v + 1, j + 1, 919, m + 3, .mma (g % 8) (v % 4) true 2, true⟩, ⟨v + 1, j + 1, 925, m + 3, .elect, false⟩, ⟨v + 1, j + 1, 938, m + 4, .mma (g % 8) (v % 4) true 3, true⟩, ⟨v + 1, j + 1, 942, m + 4, .elect, false⟩, ⟨v + 1, j + 1, 948, m + 5, .commit (emptyAt (g % 8)) [0, 1, 2, 3], true⟩] := rfl
  rw [e1]
  exact mul_a (q := { q with fl := f }) h hj t1

abbrev mFull2 (t : Thread k) (a : Nat → Nat) (p v g y : Nat) : Regs :=
  [(13, (K k)), (24, 0), (25, 3), (195, 15), (643, p), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, (steps k)), (671, 12), (672, (1 - v / 4 % 2)), (673, (g % 8)), (674, (v % 4)), (676, (v / 2 % 2)), (677, (g / 8 % 2)), (679, 0), (690, (ind (more (a v) = true))), (698, (v % 2 + 1)), (704, (adr (rk k t.1) (8 * (v % 4)))), (708, ((y + steps k) % 2 ^ 32))]


abbrev mStep2 (t : Thread k) (a : Nat → Nat) (p v g j y : Nat) : Regs :=
  [(13, (K k)), (24, 0), (25, 3), (195, 15), (643, p), (648, 4611756662049539200), (653, 4611756662049547392), (659, 66688), (661, 74880), (663, (steps k)), (671, 12), (672, (1 - v / 4 % 2)), (674, (v % 4)), (676, (v / 2 % 2)), (677, (g / 8 % 2)), (678, ((y + j) % 2 ^ 32)), (679, 0), (690, (ind (more (a v) = true))), (698, (v % 2 + 1)), (701, (((p + 128 * (v % 4)) % 2 ^ 32))), (704, (adr (rk k t.1) (8 * (v % 4)))), (708, ((y + steps k) % 2 ^ 32)), (709, (ind (j ≠ 0))), (710, (g % 8))]

/-- A step of the products. -/
theorem mul_step2 (h : Setup k d) {v g j y : Nat} {f : Bool} (hj : j < steps k) {F : List Entry}
    (cont : ∀ f : Bool, if j + 1 = steps k then Go k d t a n 953 (m + 5) 2 { q with fl := f } (mFull2 t a q.ptr v (g + 1) y) F
      else Go k d t a n 849 (m + 5) 2 { q with fl := f } (mStep2 t a q.ptr v (g + 1) (j + 1) y) F) :
    Go k d t a (n + 104) 849 m 2 { q with fl := f } (mStep2 t a q.ptr v g j y) (mul1 v j g m ++ F) := by
  have t5 (u z : Nat) :=
    let c := cont (u != 0)
    show Go k d t a (n + 10) 943 _ _ { q with fl := u != 0 } _ _ from
    dite (j + 1 = steps k) (fun hl => dite (u = 0) (fun hu => (mul_c01 (g := g) (z := z) h hl hu (by simp [hu]) (by rw [ite_eq_left hl] at c; exact c)).mono (by omega)) (fun hu => (mul_c11 (g := g) (z := z) h hl hu (by simpa using hu) (by rw [ite_eq_left hl] at c; exact c)).mono (by omega)))
      (fun hl => dite (u = 0) (fun hu => (mul_c00 (g := g) (z := z) h (by omega) hu (by simp [hu]) (by rw [ite_eq_right hl] at c; exact c)).mono (by omega)) (fun hu => (mul_c10 (g := g) (z := z) h (by omega) hu (by simpa using hu) (by rw [ite_eq_right hl] at c; exact c)).mono (by omega)))
  have t4 (u z : Nat) :=
    show Go k d t a (n + 27) 926 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b30 (q := { q with fl := u != 0 }) (n := n + 10) (g := g) (z := z) h hj hu (by simp [hu]) t5).mono (by omega)) (fun hu => (mul_b31 (q := { q with fl := u != 0 }) (n := n + 10) (g := g) (z := z) h hj hu (by simpa using hu) t5).mono (by omega))
  have t3 (u z : Nat) :=
    show Go k d t a (n + 48) 905 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b20 (q := { q with fl := u != 0 }) (n := n + 27) (g := g) (z := z) h hj hu (by simp [hu]) t4).mono (by omega)) (fun hu => (mul_b21 (q := { q with fl := u != 0 }) (n := n + 27) (g := g) (z := z) h hj hu (by simpa using hu) t4).mono (by omega))
  have t2 (u z : Nat) :=
    show Go k d t a (n + 67) 886 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b10 (q := { q with fl := u != 0 }) (n := n + 48) (g := g) (z := z) h hj hu (by simp [hu]) t3).mono (by omega)) (fun hu => (mul_b11 (q := { q with fl := u != 0 }) (n := n + 48) (g := g) (z := z) h hj hu (by simpa using hu) t3).mono (by omega))
  have t1 (u z : Nat) :=
    show Go k d t a (n + 83) 870 _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (mul_b00 (q := { q with fl := u != 0 }) (n := n + 67) (g := g) (z := z) h hj hu (by simp [hu]) t2).mono (by omega)) (fun hu => (mul_b01 (q := { q with fl := u != 0 }) (n := n + 67) (g := g) (z := z) h hj hu (by simpa using hu) t2).mono (by omega))
  have e1 : mul1 v j g m = [⟨v + 1, j + 1, 853, m, .wait (fullAt (g % 8)) (odd (g / 8 + 1)) .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 854, m, .fence (.restricted (.sharedCluster false)), false⟩, ⟨v + 1, j + 1, 855, m, .fence .tcAfter, false⟩, ⟨v + 1, j + 1, 869, m, .elect, false⟩, ⟨v + 1, j + 1, 881, m + 1, .mma (g % 8) (v % 4) (decide (j ≠ 0)) 0, true⟩, ⟨v + 1, j + 1, 885, m + 1, .elect, false⟩, ⟨v + 1, j + 1, 900, m + 2, .mma (g % 8) (v % 4) true 1, true⟩, ⟨v + 1, j + 1, 904, m + 2, .elect, false⟩, ⟨v + 1, j + 1, 919, m + 3, .mma (g % 8) (v % 4) true 2, true⟩, ⟨v + 1, j + 1, 925, m + 3, .elect, false⟩, ⟨v + 1, j + 1, 938, m + 4, .mma (g % 8) (v % 4) true 3, true⟩, ⟨v + 1, j + 1, 942, m + 4, .elect, false⟩, ⟨v + 1, j + 1, 948, m + 5, .commit (emptyAt (g % 8)) [0, 1, 2, 3], true⟩] := rfl
  rw [e1]
  exact mul_a (q := { q with fl := f }) h hj t1

end
end Lachesis.GemmSgl
