import Kernels.GemmListener.Trace

/-! # The entries of a list are in order, and count their meetings, the same for every lane of a warp -/

namespace Lachesis.GemmListener
open Front

/-! ## Runs -/

/-- A place: square, step and line. -/
abbrev Spot := Nat × Nat × Nat
def Spot.le (p q : Spot) : Prop := p.1 < q.1 ∨ p.1 = q.1 ∧ (p.2.1 < q.2.1 ∨ p.2.1 = q.2.1 ∧ p.2.2 ≤ q.2.2)
def Act.meets (x : Act) : Nat := if x.isMeet then 1 else 0

/-- The entries of `F` lie one behind another from `p` on and before `q`, and each has the number of the meetings before it, `a` at first and `b` in the end. -/
def Counted : Spot → Nat → List Entry → Nat → Spot → Prop
  | p, a, [], b, q => a = b ∧ p.le q
  | p, a, x :: F, b, q => p.le (x.v, x.j, x.i) ∧ x.m = a ∧ Counted (x.v, x.j, x.i + 1) (a + x.act.meets) F b q

/-- The meetings of a list. -/
abbrev mts (F : List Entry) : List Entry := F.filter (·.act.isMeet)

theorem Spot.le_trans {p q r : Spot} (h : p.le q) (h' : q.le r) : p.le r := by unfold Spot.le at *; omega

theorem Counted.from {p p' q : Spot} {a b : Nat} (hp : p.le p') : ∀ {F : List Entry}, Counted p' a F b q → Counted p a F b q
  | [], h => ⟨h.1, Spot.le_trans hp h.2⟩
  | _ :: _, h => ⟨Spot.le_trans hp h.1, h.2⟩

theorem Counted.append {q r : Spot} {b d : Nat} {G : List Entry} : ∀ {F : List Entry} {p : Spot} {a : Nat}, Counted p a F b q → Counted q b G d r → Counted p a (F ++ G) d r
  | [], _, _, h, h' => by obtain ⟨rfl, h⟩ := h; exact h'.from h
  | _ :: _, _, _, h, h' => ⟨h.1, h.2.1, Counted.append h.2.2 h'⟩

theorem Counted.loop {st : Nat → List Entry} {f : Nat → Nat} {p : Nat → Spot} (h : ∀ g, Counted (p g) (f g) (st g) (f (g + 1)) (p (g + 1))) :
    ∀ n g, Counted (p g) (f g) (loop st n g) (f (g + n)) (p (g + n))
  | 0, g => ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, Nat.le_refl _⟩⟩⟩
  | n + 1, g => (h g).append (by have := Counted.loop h n (g + 1); rwa [Nat.add_right_comm, Nat.add_assoc] at this)

theorem Spot.next {v j i : Nat} : Spot.le (v, j, i) (v, j, i + 1) := .inr ⟨rfl, .inr ⟨rfl, Nat.le_succ i⟩⟩

theorem Counted.le {q : Spot} {b : Nat} : ∀ {F : List Entry} {p : Spot} {a : Nat}, Counted p a F b q → a ≤ b ∧ p.le q
  | [], _, _, h => ⟨h.1.le, h.2⟩
  | _ :: _, _, _, h => ⟨Nat.le_trans (Nat.le_add_right ..) h.2.2.le.1, Spot.le_trans h.1 (Spot.le_trans Spot.next h.2.2.le.2)⟩

theorem Counted.at {q : Spot} {b : Nat} {x : Entry} : ∀ {F : List Entry} {p : Spot} {a : Nat}, Counted p a F b q → x ∈ F →
    p.le (x.v, x.j, x.i) ∧ Spot.le (x.v, x.j, x.i + 1) q ∧ a ≤ x.m ∧ x.m + x.act.meets ≤ b ∧ (x.act.isMeet = true → (mts F)[x.m - a]? = some x)
  | y :: F, p, a, h, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨h.1, h.2.2.le.2, h.2.1.ge, by rw [h.2.1]; exact h.2.2.le.1, fun hs => ?_⟩
      rw [h.2.1, Nat.sub_self]; simp [mts, List.filter_cons, hs]
    · obtain ⟨h1, h2, h3, h4, h5⟩ := h.2.2.at hx
      refine ⟨Spot.le_trans h.1 (Spot.le_trans Spot.next h1), h2, by omega, h4, fun hs => ?_⟩
      unfold Act.meets at h3 h5
      by_cases hy : y.act.isMeet
      · rw [ite_eq_left hy] at h3 h5
        rw [show x.m - a = (x.m - (a + 1)) + 1 by omega]; simpa [mts, List.filter_cons, hy] using h5 hs
      · rw [ite_eq_right hy] at h5
        simpa [mts, List.filter_cons, hy] using h5 hs

theorem Counted.pairwise {q : Spot} {b : Nat} : ∀ {F : List Entry} {p : Spot} {a : Nat}, Counted p a F b q → F.Pairwise fun x y => x.lt y ∧ x.m ≤ y.m ∧ (x.act.isMeet = true → x.m < y.m)
  | [], _, _, _ => .nil
  | x :: F, _, _, h => by
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, h.2.2.pairwise⟩
    obtain ⟨h1, -, h3, -⟩ := h.2.2.at hy
    unfold Spot.le at h1; dsimp only at h1
    have := h.2.1
    refine ⟨by unfold Entry.lt; omega, by omega, fun hs => ?_⟩
    rw [Act.meets, ite_eq_left hs] at h3; omega

/-! ## Each part is a run -/

section
variable (k : KLaunch) (c w l W : Nat) (a : Nat → Nat)

attribute [local irreducible] Counted

/-- Goes through a list whose entries stand there one by one. -/
local macro "run" : tactic => `(tactic| (
  simp only [Counted, Spot.le, Act.meets, Act.isMeet, List.cons_append, List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true, true_and, and_true, Nat.lt_irrefl, false_or, Nat.add_zero, Matrix.cons_val]
  try omega))

theorem run_inits0 : Counted (0, 0, 64) 6 ((inits0 k c).map fun p => ⟨0, 0, p.1, 6, .init p.2.1 p.2.2, true⟩) 6 (0, 0, 105) := by
  simp [Counted, Spot.le, Act.meets, Act.isMeet, inits0, loop]

theorem run_opening : Counted (0, 0, 0) 0 (opening k c w l W) (m0 w) (0, 0, 363) := by
  unfold opening
  by_cases h0 : w = 0
  · subst h0
    simp only [↓reduceIte, setUp, List.append_assoc, true_and, Nat.reduceEqDiff, List.nil_append, OfNat.zero_ne_ofNat, Nat.zero_ne_one]
    refine .append (b := 5) (q := (0, 0, 56)) ?_ (.append (b := 6) (q := (0, 0, 105)) (by rw [Counted]; exact ⟨by simp [Spot.le, op], rfl, run_inits0 k c⟩) ?_)
    · simp [Counted, Spot.le, Act.meets, Act.isMeet, op]
    · by_cases hl : l = W <;> simp [hl, Counted, Spot.le, Act.meets, Act.isMeet, op, initFence, m0, u0, u1, u3, u4, u5, u6]
  by_cases h1 : w = 1
  · subst h1; simp [Counted, Spot.le, Act.meets, Act.isMeet, op, setUp, initFence, inits1, m0, u0, u1, u3, u4, u5, u6]
  by_cases h3 : w = 3
  · subst h3; simp [Counted, Spot.le, Act.meets, Act.isMeet, op, setUp, initFence, inits3, inits6, m0, u0, u1, u3, u4, u5, u6]
  by_cases h4 : w = 4
  · subst h4; simp [Counted, Spot.le, Act.meets, Act.isMeet, op, setUp, initFence, inits4, m0, u0, u1, u3, u4, u5, u6]
  by_cases h5 : w = 5
  · subst h5; simp [Counted, Spot.le, Act.meets, Act.isMeet, op, setUp, initFence, inits5, m0, u0, u1, u3, u4, u5, u6]
  simp [h0, h1, h3, h4, h5, Counted, Spot.le, Act.meets, Act.isMeet, op, initFence, m0, u0, u1, u3, u4, u5, u6]

/-- The number of the first meeting of square `v`. -/
def mAt (v : Nat) : Nat :=
  if w = 2 then m0 w + v * (steps k + 1) else if w = 1 ∧ rk k c = 0 then m0 w + v else if w = 0 then m0 w + 3 + (if rk k c % 2 = 0 then v * (5 * steps k + 1) else 0)
  else if 4 ≤ w then m0 w + 1 + v * meets4 k else m0 w

theorem run_before : Counted (0, 0, 363) (m0 w) (before w) (mAt k c w 0) (1, 0, 0) := by
  unfold before mAt
  by_cases h0 : w = 0
  · subst h0; simp [Counted, Spot.le, Act.meets, Act.isMeet, op]
  by_cases h4 : 4 ≤ w
  · have h2 : w ≠ 2 := by omega
    have h1 : w ≠ 1 := by omega
    have h3 : w ≠ 3 := by omega
    simp [h0, h1, h2, h3, h4, Counted, Spot.le, Act.meets, Act.isMeet, op]
  · simp [h0, h4, Counted, Spot.le]

theorem run_reading {v j m : Nat} {i : Fin 5 → Nat} {q : Nat} (h : i 0 < i 1 ∧ i 1 < i 2 ∧ i 2 < i 3 ∧ i 3 < i 4 ∧ i 4 < q) : Counted (v + 1, j, i 0) m (reading v j m i) m (v + 1, j, q) := by
  unfold reading; run

theorem run_load1 {v j g m i : Nat} (hi : i = 437 ∨ i = 494 ∧ 8 ≤ j) : Counted (v + 1, j + 1, 0) m (load1 k c l W a v j g m i) (m + 1) (v + 1, j + 1 + 1, 0) := by
  unfold load1
  have e : ¬494 = 437 := by decide
  by_cases hj : j + 1 = min (steps k) 8 <;> by_cases hl : l = W <;> rcases hi with rfl | ⟨rfl, h8⟩ <;> first | omega | (simp only [e, hj, hl, ↓reduceIte]; run)

theorem run_loading (v : Nat) : Counted (v + 1, 0, 0) (m0 w + v * (steps k + 1)) (loading k c w l W a v) (m0 w + (v + 1) * (steps k + 1)) (v + 1 + 1, 0, 0) := by
  have e : (v + 1) * (steps k + 1) = v * (steps k + 1) + (steps k + 1) := Nat.succ_mul ..
  unfold loading
  dsimp only
  refine .append (b := m0 w + v * (steps k + 1) + steps k + 1) (q := (v + 1, steps k + 1, 546)) (.append (b := m0 w + v * (steps k + 1) + steps k) (q := (v + 1, steps k + 1, 0)) (.append (b := m0 w + v * (steps k + 1)) (q := (v + 1, 1, 0)) ?_ ?_) ?_) ?_
  · split <;> simp only [List.cons_append, List.nil_append] <;> run
  · have := Counted.loop (f := fun j => m0 w + v * (steps k + 1) + j) (p := fun j => (v + 1, j + 1, 0)) (fun j => run_load1 k c l W a (v := v) (j := j) (g := v * steps k + j) (m := m0 w + v * (steps k + 1) + j) (i := if j < 8 then 437 else 494) (by split <;> omega)) (steps k) 0
    simpa only [Nat.zero_add, Nat.add_zero] using this
  · run
  · unfold reading; run

theorem run_hear1 {v j g m : Nat} : Counted (v + 1, j + 1, 0) m (hear1 k c v j g m) m (v + 1, j + 1 + 1, 0) := by
  unfold hear1; run

theorem run_listening (v : Nat) : Counted (v + 1, 0, 0) (m0 w) (listening k c w v) (m0 w) (v + 1 + 1, 0, 0) := by
  unfold listening; dsimp only
  refine .append (b := m0 w) (q := (v + 1, steps k + 1, 0)) (.from (p' := (v + 1, 1, 0)) (by simp [Spot.le]) ?_) (by unfold reading; run)
  have := Counted.loop (f := fun _ => m0 w) (p := fun j => (v + 1, j + 1, 0)) (fun j => run_hear1 k c (v := v) (j := j) (g := v * steps k + j) (m := m0 w)) (steps k) 0
  simpa only [Nat.zero_add] using this

theorem run_asking (v : Nat) : Counted (v + 1, 0, 0) (m0 w + v) (asking w l v) (m0 w + (v + 1)) (v + 1 + 1, 0, 0) := by
  unfold asking reading; dsimp only
  by_cases h : l < 4 <;> simp only [h, ↓reduceIte] <;> run

theorem run_mul1 {v j g m : Nat} : Counted (v + 1, j + 1, 0) m (mul1 k v j g m) (m + 5) (v + 1, j + 1 + 1, 0) := by
  unfold mul1; split <;> run

theorem run_multiplying (v : Nat) : Counted (v + 1, 0, 0) (m0 w + 3 + if rk k c % 2 = 0 then v * (5 * steps k + 1) else 0) (multiplying k c w v)
    (m0 w + 3 + if rk k c % 2 = 0 then (v + 1) * (5 * steps k + 1) else 0) (v + 1 + 1, 0, 0) := by
  have e : (v + 1) * (5 * steps k + 1) = v * (5 * steps k + 1) + (5 * steps k + 1) := Nat.succ_mul ..
  unfold multiplying; dsimp only
  by_cases h : rk k c % 2 = 0 <;> simp only [h, ↓reduceIte]
  · generalize m0 w + 3 = m' at *
    refine .append (b := m' + v * (5 * steps k + 1) + 5 * steps k) (q := (v + 1, steps k + 1, 0)) (.append (b := m' + v * (5 * steps k + 1)) (q := (v + 1, 1, 0)) ?_ ?_) ?_
    · unfold reading; run
    · have := Counted.loop (f := fun j => m' + v * (5 * steps k + 1) + 5 * j) (p := fun j => (v + 1, j + 1, 0)) (fun j => run_mul1 k (v := v) (j := j) (g := v * steps k + j)) (steps k) 0
      simpa only [Nat.zero_add, Nat.mul_zero, Nat.add_zero] using this
    · run
  · unfold reading; run

theorem run_scales {v q m i : Nat} : Counted (v + 1, 0, i) m (scales k v q m i) m (v + 1, 0, i + 8) := by
  unfold scales
  split
  · rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]; simp only [List.map_cons, List.map_nil]; run
  · run

theorem run_scaled {v q m i i' i'' : Nat} (h0 : q = 0 → i = 1425) (h3 : q = 3 → i = 1757 ∧ 1762 < i') (h : i < i' ∧ i' + 4 < i'') :
    Counted (v + 1, 0, if q = 0 then 1423 else i) m (scaled k c w l a v q m i i' i'') (if q = 3 then m + 3 else m + 2) (v + 1, 0, i'' + 1) := by
  unfold scaled
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]; simp only [List.map_cons, List.map_nil]
  by_cases q0 : q = 0
  · subst q0; obtain rfl := h0 rfl; simp only [↓reduceIte, OfNat.zero_ne_ofNat]; run
  by_cases q3 : q = 3
  · subst q3; obtain ⟨rfl, -⟩ := h3 rfl; simp only [↓reduceIte, q0]; run
  · simp only [↓reduceIte, q0, q3]; run

theorem run_copied {v q m i i' : Nat} (h : i + 2 < i') : Counted (v + 1, 0, i) m (copied k c w a v q m i i') (m + 1) (v + 1, 0, i' + 1) := by
  unfold copied
  by_cases h4 : w = 4 <;> simp only [h4, ↓reduceIte] <;> run

theorem run_scaleRow {v m : Nat} : Counted (v + 1, 0, 1161) m (scaleRow k c w l a v m) m (v + 1, 0, 1354) := by
  unfold scaleRow
  split
  · split <;> run
  · run

theorem run_scaleCol {v m : Nat} : Counted (v + 1, 0, 1354) m (scaleCol k c w l a v m) (if field k 1304 1 = 1 then m + 1 else m) (v + 1, 0, 1376) := by
  unfold scaleCol
  split
  · split <;> run
  · run

theorem run_storing (v : Nat) : Counted (v + 1, 0, 0) (m0 w + 1 + v * meets4 k) (storing k c w l a v) (m0 w + 1 + (v + 1) * meets4 k) (v + 1 + 1, 0, 0) := by
  have e : m0 w + 1 + (v + 1) * meets4 k = (if field k 1304 1 = 1 then m0 w + 1 + v * meets4 k + 1 else m0 w + 1 + v * meets4 k) + 13 := by
    rw [Nat.succ_mul]; unfold meets4; split <;> omega
  rw [e]
  unfold storing; dsimp only
  generalize m0 w + 1 + v * meets4 k = m
  have next {i i' : Nat} (h : i ≤ i') : Spot.le (v + 1, 0, i) (v + 1, 0, i') := .inr ⟨rfl, .inr ⟨rfl, h⟩⟩
  have R := (((run_reading (v := v) (m := m) (i := ![1143, 1146, 1155, 1156, 1160]) (q := 1161) (by decide)).from (next (Nat.zero_le _))).append (run_scaleRow k c w l a)).append (run_scaleCol k c w l a)
  generalize (if field k 1304 1 = 1 then m + 1 else m) = m' at *
  have R := R.append (G := [⟨v + 1, 0, 1376, m', .query (tfullAt (v % 4)) (odd (v / 4 + 1)) .cta, false⟩]) (d := m') (r := (v + 1, 0, 1412)) (by run)
  -- One quarter: its scales, its sums, its store.
  have S (q p₀ p i i' i'' j j' : Nat) {F : List Entry} {s : Spot} {m n : Nat} (h : p₀ ≤ p ∧ p + 8 ≤ (if q = 0 then 1423 else i) ∧ i < i' ∧ i' + 4 < i'' ∧ i'' < j ∧ j + 2 < j') (h0 : q = 0 → i = 1425) (h3 : q = 3 → i = 1757 ∧ 1762 < i')
      (hF : Counted s n F m (v + 1, 0, p₀)) : Counted s n (F ++ scales k v q m p ++ scaled k c w l a v q m i i' i'' ++ copied k c w a v q (if q = 3 then m + 3 else m + 2) j j') ((if q = 3 then m + 3 else m + 2) + 1) (v + 1, 0, j' + 1) :=
    ((hF.append ((run_scales k).from (next h.1))).append ((run_scaled k c w l a h0 h3 ⟨h.2.2.1, h.2.2.2.1⟩).from (next h.2.1))).append ((run_copied k c w a h.2.2.2.2.2).from (next h.2.2.2.2.1))
  have := S 3 1746 1747 1757 1844 1851 1856 1864 (by decide) (by decide) (by decide) <| S 2 1635 1636 1646 1727 1734 1739 1745 (by decide) (by decide) (by decide) <|
    S 1 1524 1525 1535 1616 1623 1628 1634 (by decide) (by decide) (by decide) <| S 0 1412 1412 1425 1506 1513 1517 1523 (by decide) (by decide) (by decide) R
  simp only [OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, ↓reduceIte] at this
  have := this.append (G := []) (d := m' + 13) (r := (v + 1 + 1, 0, 0)) (by run)
  rw [List.append_nil] at this
  exact this

/-- The meeting numbers go on from square to square. -/
theorem run_visit (v : Nat) : Counted (v + 1, 0, 0) (mAt k c w v) (visit k c w l W a v) (mAt k c w (v + 1)) (v + 1 + 1, 0, 0) := by
  unfold visit mAt
  by_cases h2 : w = 2
  · simp only [h2, ↓reduceIte]; exact run_loading ..
  by_cases h3 : w = 3
  · subst h3
    simp only [↓reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_one, OfNat.ofNat_ne_zero, false_and, true_and, Nat.reduceLeDiff]
    split
    · exact run_listening ..
    · run
  by_cases h1 : w = 1 ∧ rk k c = 0
  · simp only [h1, and_self, ↓reduceIte, OfNat.one_ne_ofNat]; exact run_asking ..
  by_cases h0 : w = 0
  · simp only [h0, h1, ↓reduceIte, OfNat.zero_ne_ofNat, Nat.zero_ne_one, false_and]; exact run_multiplying ..
  by_cases h4 : 4 ≤ w <;> simp only [h0, h1, h2, h3, h4, false_and, ↓reduceIte]
  · exact run_storing ..
  · run

theorem run_closing (V : Nat) : ∃ b, Counted (V + 1, 0, 0) (mAt k c w V) (closing k c w V) b (V + 2, 0, 0) := by
  unfold closing mAt; dsimp only
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, show List.range 4 = [0, 1, 2, 3] from rfl]; simp only [List.map_cons, List.map_nil]
  by_cases h2 : w = 2
  · simp only [h2, ↓reduceIte]; exact ⟨m0 2 + V * (steps k + 1), by run⟩
  by_cases h3 : w = 3
  · simp only [h3, ↓reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_one, OfNat.ofNat_ne_zero, false_and, Nat.reduceLeDiff]; exact ⟨m0 3, by run⟩
  by_cases h1 : w = 1 ∧ rk k c = 0
  · simp only [h1, and_self, ↓reduceIte, OfNat.one_ne_ofNat]; exact ⟨m0 1 + V, by run⟩
  by_cases h0 : w = 0
  · simp only [h0, ↓reduceIte, OfNat.zero_ne_ofNat, Nat.zero_ne_one, false_and]
    refine ⟨(m0 0 + 3 + if rk k c % 2 = 0 then V * (5 * steps k + 1) else 0) + 2, ?_⟩
    generalize (m0 0 + 3 + if rk k c % 2 = 0 then V * (5 * steps k + 1) else 0) = m
    by_cases hr : rk k c % 2 = 0 <;> simp only [hr, ↓reduceIte] <;> run
  · simp only [h0, h1, h2, h3, ↓reduceIte]; exact ⟨if 4 ≤ w then m0 w + 1 + V * meets4 k else m0 w, by run⟩

/-- A run that ends with the number it began with has no meeting. -/
theorem Counted.none {F : List Entry} {p q : Spot} {m : Nat} (h : Counted p m F m q) : mts F = [] :=
  List.filter_eq_nil_iff.2 fun x hx hs => by have := h.at hx; rw [Act.meets, ite_eq_left hs] at this; omega

/-- What a thread does before its end. -/
theorem run_work (V : Nat) : Counted (0, 0, 0) 0 (opening k c w l W ++ before w ++ loop (visit k c w l W a) V 0) (mAt k c w V) (V + 1, 0, 0) :=
  ((run_opening k c w l W).append (run_before k c w)).append (by simpa only [Nat.zero_add] using Counted.loop (run_visit k c w l W a) V 0)
theorem run_acts (V : Nat) : ∃ b, Counted (0, 0, 0) 0 (acts k c w l W a V) b (V + 2, 0, 0) :=
  (run_closing k c w V).imp fun _ h => (run_work k c w l W a V).append h

/-! ## Each part's meetings are the same for every lane -/

variable (l' : Nat) (a' : Nat → Nat)

theorem mts_loop {st st' : Nat → List Entry} (h : ∀ g, mts (st g) = mts (st' g)) : ∀ n g, mts (loop st n g) = mts (loop st' n g)
  | 0, _ => rfl
  | n + 1, g => by simp only [loop, mts, List.filter_append]; exact congr (congrArg _ (h g)) (mts_loop h n (g + 1))

theorem mts_opening : mts (opening k c w l W) = mts (opening k c w l' W) := by
  unfold opening
  simp only [mts, List.filter_append]
  congr 2
  by_cases h : l = W <;> by_cases h' : l' = W <;> simp [h, h', op, Act.isMeet]

/-- The meetings of the parts, one by one: no condition on the lane is left. -/
local macro "same" : tactic => `(tactic| (
  simp only [mts, List.filter_append, List.filter_cons, List.filter_nil, apply_ite (List.filter fun x : Entry => x.act.isMeet), List.map_cons, List.map_nil, show List.range 4 = [0, 1, 2, 3] from rfl, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [Act.isMeet, ↓reduceIte, Bool.false_eq_true, ite_self, List.nil_append, List.append_nil]))

theorem mts_visit (v : Nat) : mts (visit k c w l W a v) = mts (visit k c w l' W a' v) := by
  unfold visit
  split
  · unfold loading; dsimp only; simp only [mts, List.filter_append]
    congr 2
    · congr 1; exact mts_loop (fun g => by unfold load1; dsimp only; same) _ _
  by_cases h3 : w = 3
  · have e (l : Nat) (a : Nat → Nat) : mts ((if w = 3 ∧ rk k c % 2 = 1 ∧ l = W then listening k c w else if w = 1 ∧ rk k c = 0 then asking w l else if w = 0 then multiplying k c w else if 4 ≤ w then storing k c w l a else fun _ => []) v) = [] := by
      subst h3; simp only [↓reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_one, OfNat.ofNat_ne_zero, false_and, true_and, Nat.reduceLeDiff]
      split
      · exact (run_listening k c 3 v).none
      · rfl
    rw [e, e]
  simp only [h3, false_and, ↓reduceIte]
  split
  · unfold asking; dsimp only; same
  split
  · rfl
  split
  · unfold storing scaleRow scaleCol scales scaled copied reading; dsimp only; same
  · rfl
end

theorem loop_add {α : Type} (st : Nat → List α) (n : Nat) : ∀ m g, loop st (m + n) g = loop st m g ++ loop st n (g + m)
  | 0, g => by simp [loop]
  | m + 1, g => by rw [Nat.add_right_comm, loop, loop, loop_add st n m, List.append_assoc, Nat.add_right_comm, Nat.add_assoc]

variable {k : KLaunch} {c w l l' W : Nat} {a a' : Nat → Nat} {V V' : Nat}

/-- Each entry comes behind those before it, by square, step and line. -/
theorem acts_lt (hK : 0 < K k) : (acts k c w l W a V).Pairwise Entry.lt :=
  (run_acts k c w l W a V).elim fun _ h => h.pairwise.imp And.left

theorem same_work : mts (opening k c w l W ++ before w ++ loop (visit k c w l W a) V 0) = mts (opening k c w l' W ++ before w ++ loop (visit k c w l' W a') V 0) := by
  have h1 := mts_opening k c w l W l'
  have h2 := mts_loop (mts_visit k c w l W a l' a') V 0
  simp only [mts, List.filter_append] at h1 h2 ⊢; rw [h1, h2]

/-- The meetings are the same for every lane of a warp, whatever it was told, if only it makes as many squares. -/
theorem same_meets : (acts k c w l W a V).filter (·.act.isMeet) = (acts k c w l' W a' V).filter (·.act.isMeet) := by
  have h : mts _ = mts _ := same_work (k := k) (c := c) (w := w) (l := l) (l' := l') (W := W) (a := a) (a' := a') (V := V)
  unfold acts; simp only [mts, List.filter_append] at h ⊢; rw [h]

/-- A meeting in a square that another lane comes to as well stands at its number among that lane's meetings. -/
theorem meet_at {x : Entry} (hx : x ∈ acts k c w l W a V) (h1 : x.act.isMeet = true) (hv : V = V' ∨ x.v ≤ V ∧ V ≤ V') : (mts (acts k c w l' W a' V'))[x.m]? = some x := by
  rcases hv with rfl | ⟨hv, hV⟩
  · obtain ⟨_, h⟩ := run_acts k c w l W a V
    rw [mts, same_meets (l' := l) (a' := a)]; exact (h.at hx).2.2.2.2 h1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hV
  have hx : x ∈ opening k c w l W ++ before w ++ loop (visit k c w l W a) V 0 := (List.mem_append.1 hx).resolve_right fun h => by
    obtain ⟨_, h'⟩ := run_closing k c w V
    have := (h'.at h).1
    unfold Spot.le at this; dsimp only at this; omega
  have := ((run_work k c w l W a V).at hx).2.2.2.2 h1
  rw [same_work (l' := l') (a' := a'), Nat.sub_zero] at this
  unfold acts
  rw [loop_add, ← List.append_assoc, List.append_assoc (_ ++ _), mts, List.filter_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 this).1]
  exact this

/-- So it is an entry of that lane too. -/
theorem meet_mem {x : Entry} (hx : x ∈ acts k c w l W a V) (h1 : x.act.isMeet = true) (hv : V = V' ∨ x.v ≤ V ∧ V ≤ V') : x ∈ acts k c w l' W a' V' :=
  (List.mem_filter.1 (List.mem_of_getElem? (meet_at hx h1 hv))).1

/-- Lanes that make different numbers of squares have the same meetings as long as both go on. -/
theorem same_meet (hK : 0 < K k) {x x' : Entry} (hx : x ∈ acts k c w l W a V) (hx' : x' ∈ acts k c w l' W a' V') (h1 : x.act.isMeet = true) (h1' : x'.act.isMeet = true) (hm : x.m = x'.m)
    (hv : V = V' ∨ x.v ≤ V ∧ V ≤ V') : x = x' :=
  Option.some.inj ((meet_at (l' := l') (a' := a') hx h1 hv).symm.trans (hm ▸ meet_at hx' h1' (.inl rfl)))

end Lachesis.GemmListener
