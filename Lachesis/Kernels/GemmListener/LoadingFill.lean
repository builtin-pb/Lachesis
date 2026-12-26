import Kernels.GemmListener.LoadingLines

/-! # The loading warp: a stage filled, whichever lane is elected

Written by `scripts/loading.py`. -/

namespace Lachesis.GemmListener
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

abbrev lFill1 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, (rk k t.1)), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (303, (steps k)), (304, (min (steps k) 8)), (305, ((K k) + 254)), (310, 4398046773376), (311, 4398046773632), (313, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (320, (min (steps k) 8)), (321, (steps k - min (steps k) 8)), (322, ((4294967297 - min (steps k) 8) % 4294967296)), (326, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (328, (64 * (rk k t.1 % 2))), (329, (1 - g / 8 % 2)), (330, (v % 2)), (331, x), (332, (v / 2 % 2)), (334, (if rk k t.1 = 0 then (v + 1) % 2 else 0)), (335, (if rk k t.1 = 0 then 1 - (v + 1) / 2 % 2 else 1)), (353, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (355, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (357, (128 * j)), (358, ((4294967297 - min (steps k) 8 + j) % 4294967296)), (359, (g % 8))]

abbrev lOut1 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, (rk k t.1)), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (303, (steps k)), (304, (min (steps k) 8)), (305, ((K k) + 254)), (310, 4398046773376), (311, 4398046773632), (313, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (320, (min (steps k) 8)), (321, (steps k - min (steps k) 8)), (322, ((4294967297 - min (steps k) 8) % 4294967296)), (326, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (328, (64 * (rk k t.1 % 2))), (329, (1 - (g + 1) / 8 % 2)), (330, (v % 2)), (331, x), (332, (v / 2 % 2)), (333, ((g + 1) % 8)), (334, (if rk k t.1 = 0 then (v + 1) % 2 else 0)), (335, (if rk k t.1 = 0 then 1 - (v + 1) / 2 % 2 else 1)), (353, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (355, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (357, (128 * j)), (358, ((4294967297 - min (steps k) 8 + j) % 4294967296))]

abbrev lFill2 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, (rk k t.1)), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (303, (steps k)), (304, (min (steps k) 8)), (305, ((K k) + 254)), (310, 4398046773376), (311, 4398046773632), (313, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (320, (min (steps k) 8)), (321, (steps k - min (steps k) 8)), (322, ((4294967297 - min (steps k) 8) % 4294967296)), (326, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (328, (64 * (rk k t.1 % 2))), (329, (1 - g / 8 % 2)), (330, (v % 2)), (331, x), (332, (v / 2 % 2)), (334, (if rk k t.1 = 0 then (v + 1) % 2 else 0)), (335, (if rk k t.1 = 0 then 1 - (v + 1) / 2 % 2 else 1)), (353, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (355, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (356, j), (387, (steps k)), (388, (g % 8))]

abbrev lOut2 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, (rk k t.1)), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (303, (steps k)), (304, (min (steps k) 8)), (305, ((K k) + 254)), (310, 4398046773376), (311, 4398046773632), (313, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (320, (min (steps k) 8)), (321, (steps k - min (steps k) 8)), (322, ((4294967297 - min (steps k) 8) % 4294967296)), (326, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (328, (64 * (rk k t.1 % 2))), (329, (1 - (g + 1) / 8 % 2)), (330, (v % 2)), (331, x), (332, (v / 2 % 2)), (333, ((g + 1) % 8)), (334, (if rk k t.1 = 0 then (v + 1) % 2 else 0)), (335, (if rk k t.1 = 0 then 1 - (v + 1) / 2 % 2 else 1)), (353, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (355, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (356, j), (387, (steps k))]

abbrev lFull {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, (rk k t.1)), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (218, (slice k t.1 a v)), (219, 0), (278, (field k 1968 4)), (303, (steps k)), (304, (min (steps k) 8)), (305, ((K k) + 254)), (310, 4398046773376), (311, 4398046773632), (313, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (320, (min (steps k) 8)), (321, (steps k - min (steps k) 8)), (322, ((4294967297 - min (steps k) 8) % 4294967296)), (326, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (328, (64 * (rk k t.1 % 2))), (329, (1 - g / 8 % 2)), (330, (v % 2)), (331, x), (332, (v / 2 % 2)), (333, (g % 8)), (334, (if rk k t.1 = 0 then (v + 1) % 2 else 0)), (335, (if rk k t.1 = 0 then 1 - (v + 1) / 2 % 2 else 1))]

abbrev lHead {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, (rk k t.1)), (193, ((5 * 2 ^ (rk k t.1 % 2)))), (194, (cx k t.1 % 2)), (195, (cy k t.1 % 2)), (217, (across2 k t.1 a v)), (218, (slice k t.1 a v)), (219, 0), (221, (down2 k t.1 a v)), (278, (field k 1968 4)), (303, (steps k)), (304, (min (steps k) 8)), (305, ((K k) + 254)), (310, 4398046773376), (311, 4398046773632), (313, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (320, (min (steps k) 8)), (321, (steps k - min (steps k) 8)), (322, ((4294967297 - min (steps k) 8) % 4294967296)), (326, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (328, (64 * (rk k t.1 % 2))), (329, (1 - g / 8 % 2)), (330, (v % 2)), (331, x), (332, (v / 2 % 2)), (333, (g % 8)), (334, (if rk k t.1 = 0 then v % 2 else 0)), (335, (if rk k t.1 = 0 then 1 - v / 2 % 2 else 1))]

theorem ent1_1 (hw : ln t = el t) {v j g : Nat} : load1 k t.1 (ln t) (el t) a v j g m 428 =
    [⟨v + 1, j + 1, 433, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 434, m, .fence (.restricted (.sharedCluster false)), false⟩, ⟨v + 1, j + 1, 437, m, .arrive (rk k t.1) (fullAt (g % 8)) 24576 .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 446, m, .elect, false⟩, ⟨v + 1, j + 1, 456, m + 1, .load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 462, m + 1, .load [(rk k t.1)] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2)) (slice k t.1 a v), true⟩] := by
  unfold load1; simp only [hw, ite_true, ite_false]; rfl

theorem ent1_0 (hw : ¬ln t = el t) {v j g : Nat} : load1 k t.1 (ln t) (el t) a v j g m 428 =
    [⟨v + 1, j + 1, 433, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 434, m, .fence (.restricted (.sharedCluster false)), false⟩, ⟨v + 1, j + 1, 446, m, .elect, false⟩, ⟨v + 1, j + 1, 456, m + 1, .load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 462, m + 1, .load [(rk k t.1)] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2)) (slice k t.1 a v), true⟩] := by
  unfold load1; simp only [hw, ite_true, ite_false]; rfl

theorem fill1 (h : Setup k d) {v j g x : Nat} (hx : x = if ln t = el t then 0 else 1) (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ q' : St, Go k d t a n 463 (m + 1) 2 q' (lOut1 t a x v g j) F) :
    Go k d t a (n + 35) 428 m 2 q (lFill1 t a x v g j) (load1 k t.1 (ln t) (el t) a v j g m 428 ++ F) := by
  have tail (u z : Nat) :=
    let c := cont { q with fl := u != 0 }
    show Go k d t a (n + 16) _ _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (load1_b0 (g := g) (z := z) h hj hs hu (by simp [hu]) c).mono (by omega)) (fun hu => (load1_b1 (g := g) (z := z) h hj hs hu (by simpa using hu) c).mono (by omega))
  by_cases hw : ln t = el t
  · rw [ent1_1 hw]; obtain rfl : x = 0 := by rw [hx, ite_eq_left hw]
    exact (load1_a1 h tail).mono (by omega)
  · rw [ent1_0 hw]; obtain rfl : x = 1 := by rw [hx, ite_eq_right hw]
    exact (load1_a0 h tail).mono (by omega)

theorem ent2_1 (hw : ln t = el t) {v j g : Nat} : load1 k t.1 (ln t) (el t) a v j g m 473 =
    [⟨v + 1, j + 1, 478, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 479, m, .fence (.restricted (.sharedCluster false)), false⟩, ⟨v + 1, j + 1, 482, m, .arrive (rk k t.1) (fullAt (g % 8)) 24576 .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 491, m, .elect, false⟩, ⟨v + 1, j + 1, 502, m + 1, .load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 508, m + 1, .load [(rk k t.1)] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2)) (slice k t.1 a v), true⟩] := by
  unfold load1; simp only [hw, ite_true, ite_false]; rfl

theorem ent2_0 (hw : ¬ln t = el t) {v j g : Nat} : load1 k t.1 (ln t) (el t) a v j g m 473 =
    [⟨v + 1, j + 1, 478, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 479, m, .fence (.restricted (.sharedCluster false)), false⟩, ⟨v + 1, j + 1, 491, m, .elect, false⟩, ⟨v + 1, j + 1, 502, m + 1, .load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 508, m + 1, .load [(rk k t.1)] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2)) (slice k t.1 a v), true⟩] := by
  unfold load1; simp only [hw, ite_true, ite_false]; rfl

theorem fill2 (h : Setup k d) {v j g x : Nat} (hx : x = if ln t = el t then 0 else 1) (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ q' : St, Go k d t a n 509 (m + 1) 2 q' (lOut2 t a x v g j) F) :
    Go k d t a (n + 36) 473 m 2 q (lFill2 t a x v g j) (load1 k t.1 (ln t) (el t) a v j g m 473 ++ F) := by
  have tail (u z : Nat) :=
    let c := cont { q with fl := u != 0 }
    show Go k d t a (n + 17) _ _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (load2_b0 (g := g) (z := z) h hj hs hu (by simp [hu]) c).mono (by omega)) (fun hu => (load2_b1 (g := g) (z := z) h hj hs hu (by simpa using hu) c).mono (by omega))
  by_cases hw : ln t = el t
  · rw [ent2_1 hw]; obtain rfl : x = 0 := by rw [hx, ite_eq_left hw]
    exact (load2_a1 h tail).mono (by omega)
  · rw [ent2_0 hw]; obtain rfl : x = 1 := by rw [hx, ite_eq_right hw]
    exact (load2_a0 h tail).mono (by omega)

end
end Lachesis.GemmListener
