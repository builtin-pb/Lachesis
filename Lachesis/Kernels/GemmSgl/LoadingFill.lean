import Kernels.GemmSgl.LoadingLines

/-! # The loading warp: a stage filled, whichever lane is elected

Written by `scripts/loading.py`. -/

namespace Lachesis.GemmSgl
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

abbrev lFill1 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, (rk k t.1)), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (209, (slice k t.1 a v)), (210, 0), (265, (ind (¬turned k))), (288, (steps k)), (289, (min (steps k) 8)), (290, ((K k) + 254)), (295, 4398046773376), (296, 4398046773632), (303, (min (steps k) 8)), (304, (steps k - min (steps k) 8)), (305, ((4294967297 - min (steps k) 8) % 4294967296)), (309, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (311, (64 * (rk k t.1 % 2))), (312, (1 - g / 8 % 2)), (314, x), (315, (v % 2)), (316, (v / 2 % 2)), (317, (if rk k t.1 = 0 then (v + 1) % 2 else 0)), (318, (if rk k t.1 = 0 then 1 - (v + 1) / 2 % 2 else 1)), (336, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (338, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (340, (128 * j)), (341, ((4294967297 - min (steps k) 8 + j) % 4294967296)), (342, (g % 8))]

abbrev lOut1 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, (rk k t.1)), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (209, (slice k t.1 a v)), (210, 0), (265, (ind (¬turned k))), (288, (steps k)), (289, (min (steps k) 8)), (290, ((K k) + 254)), (295, 4398046773376), (296, 4398046773632), (303, (min (steps k) 8)), (304, (steps k - min (steps k) 8)), (305, ((4294967297 - min (steps k) 8) % 4294967296)), (309, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (311, (64 * (rk k t.1 % 2))), (312, (1 - (g + 1) / 8 % 2)), (313, ((g + 1) % 8)), (314, x), (315, (v % 2)), (316, (v / 2 % 2)), (317, (if rk k t.1 = 0 then (v + 1) % 2 else 0)), (318, (if rk k t.1 = 0 then 1 - (v + 1) / 2 % 2 else 1)), (336, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (338, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (340, (128 * j)), (341, ((4294967297 - min (steps k) 8 + j) % 4294967296))]

abbrev lFill2 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, (rk k t.1)), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (209, (slice k t.1 a v)), (210, 0), (265, (ind (¬turned k))), (288, (steps k)), (289, (min (steps k) 8)), (290, ((K k) + 254)), (295, 4398046773376), (296, 4398046773632), (303, (min (steps k) 8)), (304, (steps k - min (steps k) 8)), (305, ((4294967297 - min (steps k) 8) % 4294967296)), (309, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (311, (64 * (rk k t.1 % 2))), (312, (1 - g / 8 % 2)), (314, x), (315, (v % 2)), (316, (v / 2 % 2)), (317, (if rk k t.1 = 0 then (v + 1) % 2 else 0)), (318, (if rk k t.1 = 0 then 1 - (v + 1) / 2 % 2 else 1)), (336, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (338, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (339, j), (371, (steps k)), (372, (g % 8))]

abbrev lOut2 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, (rk k t.1)), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (209, (slice k t.1 a v)), (210, 0), (265, (ind (¬turned k))), (288, (steps k)), (289, (min (steps k) 8)), (290, ((K k) + 254)), (295, 4398046773376), (296, 4398046773632), (303, (min (steps k) 8)), (304, (steps k - min (steps k) 8)), (305, ((4294967297 - min (steps k) 8) % 4294967296)), (309, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (311, (64 * (rk k t.1 % 2))), (312, (1 - (g + 1) / 8 % 2)), (313, ((g + 1) % 8)), (314, x), (315, (v % 2)), (316, (v / 2 % 2)), (317, (if rk k t.1 = 0 then (v + 1) % 2 else 0)), (318, (if rk k t.1 = 0 then 1 - (v + 1) / 2 % 2 else 1)), (336, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (338, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (339, j), (371, (steps k))]

abbrev lFull {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, (rk k t.1)), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (209, (slice k t.1 a v)), (210, 0), (265, (ind (¬turned k))), (288, (steps k)), (289, (min (steps k) 8)), (290, ((K k) + 254)), (295, 4398046773376), (296, 4398046773632), (303, (min (steps k) 8)), (304, (steps k - min (steps k) 8)), (305, ((4294967297 - min (steps k) 8) % 4294967296)), (309, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (311, (64 * (rk k t.1 % 2))), (312, (1 - g / 8 % 2)), (313, (g % 8)), (314, x), (315, (v % 2)), (316, (v / 2 % 2)), (317, (if rk k t.1 = 0 then (v + 1) % 2 else 0)), (318, (if rk k t.1 = 0 then 1 - (v + 1) / 2 % 2 else 1)), (401, 1)]

abbrev lHead {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, (rk k t.1)), (189, (8192 * (rk k t.1 / 2))), (191, ((5 * 2 ^ (rk k t.1 % 2)))), (192, (cx k t.1 % 2)), (193, (cy k t.1 % 2)), (208, (across2 k t.1 a v)), (209, (slice k t.1 a v)), (210, 0), (212, (down2 k t.1 a v)), (265, (ind (¬turned k))), (288, (steps k)), (289, (min (steps k) 8)), (290, ((K k) + 254)), (295, 4398046773376), (296, 4398046773632), (303, (min (steps k) 8)), (304, (steps k - min (steps k) 8)), (305, ((4294967297 - min (steps k) 8) % 4294967296)), (309, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (311, (64 * (rk k t.1 % 2))), (312, (1 - g / 8 % 2)), (313, (g % 8)), (314, x), (315, (v % 2)), (316, (v / 2 % 2)), (317, (if rk k t.1 = 0 then v % 2 else 0)), (318, (if rk k t.1 = 0 then 1 - v / 2 % 2 else 1))]

theorem ent1_1 (hw : ln t = el t) {v j g : Nat} : load1 k t.1 (ln t) (el t) a v j g m 410 =
    [⟨v + 1, j + 1, 415, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 416, m, .fence (.restricted (.sharedCluster false)), false⟩, ⟨v + 1, j + 1, 419, m, .arrive (rk k t.1) (fullAt (g % 8)) 24576 .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 428, m, .elect, false⟩, ⟨v + 1, j + 1, 440, m + 1, .load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 445, m + 1, .load [(rk k t.1)] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2)) (slice k t.1 a v), true⟩] := by
  unfold load1; simp only [hw, ite_true, ite_false]; rfl

theorem ent1_0 (hw : ¬ln t = el t) {v j g : Nat} : load1 k t.1 (ln t) (el t) a v j g m 410 =
    [⟨v + 1, j + 1, 415, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 416, m, .fence (.restricted (.sharedCluster false)), false⟩, ⟨v + 1, j + 1, 428, m, .elect, false⟩, ⟨v + 1, j + 1, 440, m + 1, .load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 445, m + 1, .load [(rk k t.1)] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2)) (slice k t.1 a v), true⟩] := by
  unfold load1; simp only [hw, ite_true, ite_false]; rfl

theorem fill1 (h : Setup k d) {v j g x : Nat} (hx : x = if ln t = el t then 0 else 1) (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ q' : St, Go k d t a n 446 (m + 1) 2 q' (lOut1 t a x v g j) F) :
    Go k d t a (n + 36) 410 m 2 q (lFill1 t a x v g j) (load1 k t.1 (ln t) (el t) a v j g m 410 ++ F) := by
  have tail (u z : Nat) :=
    let c := cont { q with fl := u != 0 }
    show Go k d t a (n + 17) _ _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (load1_b0 (g := g) (z := z) h hj hs hu (by simp [hu]) c).mono (by omega)) (fun hu => (load1_b1 (g := g) (z := z) h hj hs hu (by simpa using hu) c).mono (by omega))
  by_cases hw : ln t = el t
  · rw [ent1_1 hw]; obtain rfl : x = 0 := by rw [hx, ite_eq_left hw]
    exact (load1_a1 h tail).mono (by omega)
  · rw [ent1_0 hw]; obtain rfl : x = 1 := by rw [hx, ite_eq_right hw]
    exact (load1_a0 h tail).mono (by omega)

theorem ent2_1 (hw : ln t = el t) {v j g : Nat} : load1 k t.1 (ln t) (el t) a v j g m 456 =
    [⟨v + 1, j + 1, 461, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 462, m, .fence (.restricted (.sharedCluster false)), false⟩, ⟨v + 1, j + 1, 465, m, .arrive (rk k t.1) (fullAt (g % 8)) 24576 .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 474, m, .elect, false⟩, ⟨v + 1, j + 1, 487, m + 1, .load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 492, m + 1, .load [(rk k t.1)] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2)) (slice k t.1 a v), true⟩] := by
  unfold load1; simp only [hw, ite_true, ite_false]; rfl

theorem ent2_0 (hw : ¬ln t = el t) {v j g : Nat} : load1 k t.1 (ln t) (el t) a v j g m 456 =
    [⟨v + 1, j + 1, 461, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 462, m, .fence (.restricted (.sharedCluster false)), false⟩, ⟨v + 1, j + 1, 474, m, .elect, false⟩, ⟨v + 1, j + 1, 487, m + 1, .load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 492, m + 1, .load [(rk k t.1)] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2)) (slice k t.1 a v), true⟩] := by
  unfold load1; simp only [hw, ite_true, ite_false]; rfl

theorem fill2 (h : Setup k d) {v j g x : Nat} (hx : x = if ln t = el t then 0 else 1) (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ q' : St, Go k d t a n 493 (m + 1) 2 q' (lOut2 t a x v g j) F) :
    Go k d t a (n + 37) 456 m 2 q (lFill2 t a x v g j) (load1 k t.1 (ln t) (el t) a v j g m 456 ++ F) := by
  have tail (u z : Nat) :=
    let c := cont { q with fl := u != 0 }
    show Go k d t a (n + 18) _ _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (load2_b0 (g := g) (z := z) h hj hs hu (by simp [hu]) c).mono (by omega)) (fun hu => (load2_b1 (g := g) (z := z) h hj hs hu (by simpa using hu) c).mono (by omega))
  by_cases hw : ln t = el t
  · rw [ent2_1 hw]; obtain rfl : x = 0 := by rw [hx, ite_eq_left hw]
    exact (load2_a1 h tail).mono (by omega)
  · rw [ent2_0 hw]; obtain rfl : x = 1 := by rw [hx, ite_eq_right hw]
    exact (load2_a0 h tail).mono (by omega)

end
end Lachesis.GemmSgl
