import Kernels.GemmListener.LoadingLines

/-! # The loading warp: a stage filled, whichever lane is elected

Written by `scripts/loading.py`. -/

namespace Lachesis.GemmListener
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

abbrev lFill1 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, (rk k t.1)), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (306, (steps k)), (307, (min (steps k) 8)), (308, ((K k) + 254)), (313, 4398046773376), (314, 4398046773632), (316, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (323, (min (steps k) 8)), (324, (steps k - min (steps k) 8)), (325, ((4294967297 - min (steps k) 8) % 4294967296)), (329, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (331, (64 * (rk k t.1 % 2))), (332, (1 - g / 8 % 2)), (333, (v % 2)), (334, x), (335, (v / 2 % 2)), (337, (if rk k t.1 = 0 then (v + 1) % 2 else 0)), (338, (if rk k t.1 = 0 then 1 - (v + 1) / 2 % 2 else 1)), (356, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (358, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (366, (128 * j)), (367, ((4294967297 - min (steps k) 8 + j) % 4294967296)), (368, (g % 8))]

abbrev lOut1 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, (rk k t.1)), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (306, (steps k)), (307, (min (steps k) 8)), (308, ((K k) + 254)), (313, 4398046773376), (314, 4398046773632), (316, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (323, (min (steps k) 8)), (324, (steps k - min (steps k) 8)), (325, ((4294967297 - min (steps k) 8) % 4294967296)), (329, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (331, (64 * (rk k t.1 % 2))), (332, (1 - (g + 1) / 8 % 2)), (333, (v % 2)), (334, x), (335, (v / 2 % 2)), (336, ((g + 1) % 8)), (337, (if rk k t.1 = 0 then (v + 1) % 2 else 0)), (338, (if rk k t.1 = 0 then 1 - (v + 1) / 2 % 2 else 1)), (356, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (358, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (366, (128 * j)), (367, ((4294967297 - min (steps k) 8 + j) % 4294967296))]

abbrev lFill2 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, (rk k t.1)), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (306, (steps k)), (307, (min (steps k) 8)), (308, ((K k) + 254)), (313, 4398046773376), (314, 4398046773632), (316, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (323, (min (steps k) 8)), (324, (steps k - min (steps k) 8)), (325, ((4294967297 - min (steps k) 8) % 4294967296)), (329, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (331, (64 * (rk k t.1 % 2))), (332, (1 - g / 8 % 2)), (333, (v % 2)), (334, x), (335, (v / 2 % 2)), (337, (if rk k t.1 = 0 then (v + 1) % 2 else 0)), (338, (if rk k t.1 = 0 then 1 - (v + 1) / 2 % 2 else 1)), (356, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (358, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (365, j), (408, (steps k)), (409, (g % 8))]

abbrev lOut2 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, (rk k t.1)), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (306, (steps k)), (307, (min (steps k) 8)), (308, ((K k) + 254)), (313, 4398046773376), (314, 4398046773632), (316, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (323, (min (steps k) 8)), (324, (steps k - min (steps k) 8)), (325, ((4294967297 - min (steps k) 8) % 4294967296)), (329, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (331, (64 * (rk k t.1 % 2))), (332, (1 - (g + 1) / 8 % 2)), (333, (v % 2)), (334, x), (335, (v / 2 % 2)), (336, ((g + 1) % 8)), (337, (if rk k t.1 = 0 then (v + 1) % 2 else 0)), (338, (if rk k t.1 = 0 then 1 - (v + 1) / 2 % 2 else 1)), (356, ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (358, ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2))), (365, j), (408, (steps k))]

abbrev lFull {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, (rk k t.1)), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (221, (slice k t.1 a v)), (222, 0), (281, (field k 1968 4)), (306, (steps k)), (307, (min (steps k) 8)), (308, ((K k) + 254)), (313, 4398046773376), (314, 4398046773632), (316, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (323, (min (steps k) 8)), (324, (steps k - min (steps k) 8)), (325, ((4294967297 - min (steps k) 8) % 4294967296)), (329, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (331, (64 * (rk k t.1 % 2))), (332, (1 - g / 8 % 2)), (333, (v % 2)), (334, x), (335, (v / 2 % 2)), (336, (g % 8)), (337, (if rk k t.1 = 0 then (v + 1) % 2 else 0)), (338, (if rk k t.1 = 0 then 1 - (v + 1) / 2 % 2 else 1))]

abbrev lHead {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, (rk k t.1)), (196, ((5 * 2 ^ (rk k t.1 % 2)))), (197, (cx k t.1 % 2)), (198, (cy k t.1 % 2)), (220, (across2 k t.1 a v)), (221, (slice k t.1 a v)), (222, 0), (224, (down2 k t.1 a v)), (281, (field k 1968 4)), (306, (steps k)), (307, (min (steps k) 8)), (308, ((K k) + 254)), (313, 4398046773376), (314, 4398046773632), (316, (adr (rk k t.1) (8192 * (rk k t.1 / 2)))), (323, (min (steps k) 8)), (324, (steps k - min (steps k) 8)), (325, ((4294967297 - min (steps k) 8) % 4294967296)), (329, (128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2))), (331, (64 * (rk k t.1 % 2))), (332, (1 - g / 8 % 2)), (333, (v % 2)), (334, x), (335, (v / 2 % 2)), (336, (g % 8)), (337, (if rk k t.1 = 0 then v % 2 else 0)), (338, (if rk k t.1 = 0 then 1 - v / 2 % 2 else 1))]

theorem ent1_1 (hw : ln t = el t) {v j g : Nat} : load1 k t.1 (ln t) (el t) a v j g m 437 =
    [⟨v + 1, j + 1, 442, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 443, m, .fence (.restricted (.sharedCluster false)), false⟩, ⟨v + 1, j + 1, 446, m, .arrive (rk k t.1) (fullAt (g % 8)) 24576 .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 456, m, .query (emptyAt ((g + 1) % 8)) (odd ((g + 1) / 8)) .cta, false⟩, ⟨v + 1, j + 1, 461, m, .elect, false⟩, ⟨v + 1, j + 1, 471, m + 1, .load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 477, m + 1, .load [(rk k t.1)] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2)) (slice k t.1 a v), true⟩] ++ (if j + 1 = min (steps k) 8 then [⟨v + 1, j + 1, 489, m + 1, .query (emptyAt ((g + 1) % 8)) (odd ((g + 1) / 8)) .cta, false⟩] else []) := by
  unfold load1; simp only [hw, ite_true, ite_false]; rfl

theorem ent1_0 (hw : ¬ln t = el t) {v j g : Nat} : load1 k t.1 (ln t) (el t) a v j g m 437 =
    [⟨v + 1, j + 1, 442, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 443, m, .fence (.restricted (.sharedCluster false)), false⟩, ⟨v + 1, j + 1, 456, m, .query (emptyAt ((g + 1) % 8)) (odd ((g + 1) / 8)) .cta, false⟩, ⟨v + 1, j + 1, 461, m, .elect, false⟩, ⟨v + 1, j + 1, 471, m + 1, .load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 477, m + 1, .load [(rk k t.1)] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2)) (slice k t.1 a v), true⟩] ++ (if j + 1 = min (steps k) 8 then [⟨v + 1, j + 1, 489, m + 1, .query (emptyAt ((g + 1) % 8)) (odd ((g + 1) / 8)) .cta, false⟩] else []) := by
  unfold load1; simp only [hw, ite_true, ite_false]; rfl

theorem fill1 (h : Setup k d) {v j g x : Nat} (hx : x = if ln t = el t then 0 else 1) (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ q' : St, Go k d t a n 478 (m + 1) 2 q' (lOut1 t a x v g j) ((if j + 1 = min (steps k) 8 then [⟨v + 1, j + 1, 489, m + 1, .query (emptyAt ((g + 1) % 8)) (odd ((g + 1) / 8)) .cta, false⟩] else []) ++ F)) :
    Go k d t a (n + 41) 437 m 2 q (lFill1 t a x v g j) (load1 k t.1 (ln t) (el t) a v j g m 437 ++ F) := by
  have tail (u z : Nat) :=
    let c := cont { q with fl := u != 0 }
    show Go k d t a (n + 16) _ _ _ { q with fl := u != 0 } _ _ from
    dite (u = 0) (fun hu => (load1_b0 (g := g) (z := z) h hj hs hu (by simp [hu]) c).mono (by omega)) (fun hu => (load1_b1 (g := g) (z := z) h hj hs hu (by simpa using hu) c).mono (by omega))
  by_cases hw : ln t = el t
  · rw [ent1_1 hw]; obtain rfl : x = 0 := by rw [hx, ite_eq_left hw]
    exact (load1_a1 h tail).mono (by omega)
  · rw [ent1_0 hw]; obtain rfl : x = 1 := by rw [hx, ite_eq_right hw]
    exact (load1_a0 h tail).mono (by omega)

theorem ent2_1 (hw : ln t = el t) {v j g : Nat} : load1 k t.1 (ln t) (el t) a v j g m 494 =
    [⟨v + 1, j + 1, 499, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 500, m, .fence (.restricted (.sharedCluster false)), false⟩, ⟨v + 1, j + 1, 503, m, .arrive (rk k t.1) (fullAt (g % 8)) 24576 .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 513, m, .query (emptyAt ((g + 1) % 8)) (odd ((g + 1) / 8)) .cta, false⟩, ⟨v + 1, j + 1, 518, m, .elect, false⟩, ⟨v + 1, j + 1, 529, m + 1, .load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 535, m + 1, .load [(rk k t.1)] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2)) (slice k t.1 a v), true⟩] ++ (if j + 1 = min (steps k) 8 then [⟨v + 1, j + 1, 489, m + 1, .query (emptyAt ((g + 1) % 8)) (odd ((g + 1) / 8)) .cta, false⟩] else []) := by
  unfold load1; simp only [hw, ite_true, ite_false]; rfl

theorem ent2_0 (hw : ¬ln t = el t) {v j g : Nat} : load1 k t.1 (ln t) (el t) a v j g m 494 =
    [⟨v + 1, j + 1, 499, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 500, m, .fence (.restricted (.sharedCluster false)), false⟩, ⟨v + 1, j + 1, 513, m, .query (emptyAt ((g + 1) % 8)) (odd ((g + 1) / 8)) .cta, false⟩, ⟨v + 1, j + 1, 518, m, .elect, false⟩, ⟨v + 1, j + 1, 529, m + 1, .load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) ((firstRow k t.1 a v) + 128 * (rk k t.1 % 2) + 64 * (rk k t.1 / 2)) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 535, m + 1, .load [(rk k t.1)] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) ((firstCol k t.1 a v) + 64 * (rk k t.1 % 2)) (slice k t.1 a v), true⟩] ++ (if j + 1 = min (steps k) 8 then [⟨v + 1, j + 1, 489, m + 1, .query (emptyAt ((g + 1) % 8)) (odd ((g + 1) / 8)) .cta, false⟩] else []) := by
  unfold load1; simp only [hw, ite_true, ite_false]; rfl

theorem fill2 (h : Setup k d) {v j g x : Nat} (hx : x = if ln t = el t then 0 else 1) (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ q' : St, Go k d t a n 536 (m + 1) 2 q' (lOut2 t a x v g j) ((if j + 1 = min (steps k) 8 then [⟨v + 1, j + 1, 489, m + 1, .query (emptyAt ((g + 1) % 8)) (odd ((g + 1) / 8)) .cta, false⟩] else []) ++ F)) :
    Go k d t a (n + 42) 494 m 2 q (lFill2 t a x v g j) (load1 k t.1 (ln t) (el t) a v j g m 494 ++ F) := by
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
