import Kernels.MegaMoeEightGpus.Short1

/-! # The loops that count -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- A term of one number. -/
def oneOf (v : Nat) : Term → Bool
  | .lit _ => true
  | .var u => Nat.beq u v
  | .unary _ x | .part x _ _ | .disp x _ _ => oneOf v x
  | .binary _ x y => oneOf v x && oneOf v y
  | .ternary _ x y z => oneOf v x && oneOf v y && oneOf v z
theorem one_eval {v : Nat} {ρ : Valuation} : ∀ {t : Term}, oneOf v t = true → t.eval ρ = t.eval fun _ => ρ v
  | .lit _, _ => rfl
  | .var u, h => by obtain rfl := Nat.beq_eq.symm ▸ h; rfl
  | .unary _ x, h | .part x _ _, h | .disp x _ _, h => by simp only [Term.eval]; rw [one_eval (t := x) h]
  | .binary _ x y, h => by
    simp only [oneOf, Bool.and_eq_true] at h
    simp only [Term.eval]; rw [one_eval h.1, one_eval h.2]
  | .ternary _ x y z, h => by
    simp only [oneOf, Bool.and_eq_true] at h
    simp only [Term.eval]; rw [one_eval h.1.1, one_eval h.1.2, one_eval h.2]

/-- Towards a number `M` that is met before the count wraps. -/
theorem ne_grow {a s M : Nat} (hs : s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 8) (ha : a % s = 0) (hM : M % s = 0) (h : (a + s) % 2 ^ 32 ≠ M % 2 ^ 32) :
    (a + (2 ^ 32 - M % 2 ^ 32)) % 2 ^ 32 < ((a + s) % 2 ^ 32 + (2 ^ 32 - M % 2 ^ 32)) % 2 ^ 32 := by
  rcases hs with rfl | rfl | rfl | rfl <;> omega

/-- The shape of a loop: its head, the line before it, the line that leads back, its lines, its count and the step. -/
def loopOk (H F G v s : Nat) (D : List (Nat × Nat)) : Bool :=
  domOk H D && decide (predT H = [F, G]) && (cutOf H).isSome && !within D H && within D G && Nat.blt H tlen && decide (0 < H ∧ G < tlen) && decide (headOfVar v = some H) && Nat.ble 100000 v && sets G H v (.binary (.add 32) (.var v) (.lit s))

namespace World
/-- A loop's count in the next turn. -/
theorem next_turn {H F G v s : Nat} {D : List (Nat × Nat)} (ok : loopOk H F G v s D = true) {t : Thread k} (g : Nat → Nat) (hg : ∀ i, g i < 2 ^ 32)
    (again : ∀ {i j}, j ≤ i → i < (W.runs t).length → W.pc t j = H → W.pc t i = G → W.pc t (i + 1) = H → (∀ m, j < m → m ≤ i → within D (W.pc t m) = true) → W.ρ t i v = W.ρ t j v → W.ρ t (i + 1) v = (W.ρ t j v + s) % 2 ^ 32 → g j < g (i + 1)) :
    cnt (W.st t) H (W.runs t).length ≤ 2 ^ 32 * cnt (W.st t) F (W.runs t).length := by
  unfold loopOk at ok
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, blt_dec, ble_dec] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := ok
  have T := W.way t
  refine T.turns h1 h2 ⟨h3, h4, h5, h6, h7.1⟩ g (fun i _ _ => hg i) (fun {i j} b1 b2 b3 b4 b5 b6 => ?_) le_rfl
  have e1 : W.ρ t i v = W.ρ t j v := T.same h8 h9 b1 (by omega) fun m m1 m2 m3 => by have := b6 m m1 m2; rw [m3, h4] at this; cases this
  have e2 : W.ρ t (i + 1) v = _ := T.set (i := i) (by omega) b4 b5 h10 (by simp [late, ble_dec, h9])
  simp only [Term.eval, op_add] at e2
  exact again b1 (by omega) b3 b4 b5 b6 e1 (by rw [e2, e1])

/-- A loop whose count, by some number `g` of it, grows with each turn. -/
theorem loop_by {H F G v s : Nat} {D : List (Nat × Nat)} (ok : loopOk H F G v s D = true) (g : Nat → Nat) (hg : ∀ x, g x < 2 ^ 32) {t : Thread k}
    (grow : ∀ i < (W.runs t).length, W.pc t i = G → W.pc t (i + 1) = H → g (W.ρ t i v) < g ((W.ρ t i v + s) % 2 ^ 32)) :
    cnt (W.st t) H (W.runs t).length ≤ 2 ^ 32 * cnt (W.st t) F (W.runs t).length :=
  next_turn ok (fun i => g (W.ρ t i v)) (fun i => hg _) fun {i j} b1 b2 b3 b4 b5 b6 e1 e2 => by
    have := grow i b2 b4 b5
    rwa [e1, ← e2] at this

/-- A loop that goes round until its count is a number `tM`, which rests on what line `K` gave. -/
theorem loop_ne {H F G v s K j0 : Nat} {tM : Term} {D : List (Nat × Nat)} (ok : loopOk H F G v s D = true) (hs : s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 8) (hM : oneOf (ans K j0) tM = true ∧ ∀ y, tM.eval (fun _ => y) % s = 0) (hK : j0 < 8 ∧ K < len ∧ within D K = false ∧ K ≠ H) {t : Thread k}
    (first : ∀ i < (W.runs t).length, W.pc t i = F → W.pc t (i + 1) = H → W.ρ t (i + 1) v % s = 0)
    (hne : ∀ i < (W.runs t).length, W.pc t i = G → W.pc t (i + 1) = H → (W.ρ t i v + s) % 2 ^ 32 ≠ tM.eval (W.ρ t i) % 2 ^ 32) :
    cnt (W.st t) H (W.runs t).length ≤ 2 ^ 32 * cnt (W.st t) F (W.runs t).length := by
  have T := W.way t
  have ok' := ok
  unfold loopOk at ok'
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, blt_dec, ble_dec] at ok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := ok'
  have div : ∀ {i}, i ≤ (W.runs t).length → W.pc t i = H → W.ρ t i v % s = 0 := fun {i} hi hq =>
    head_inv W (R := fun i => W.ρ t i v % s = 0) (by omega) h6 h3 (fun j hj hq hpr ih => by
      rw [h2] at hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with h | h
      · exact first j hj h hq
      · obtain ⟨m, m1, m2, m3⟩ := T.since_dom h1 hj.le (h.symm ▸ h5 : within D (W.pc t j) = true) (show W.pc t j < tlen by rw [h]; exact h7.2)
        have e1 : W.ρ t j v = W.ρ t m v := T.same h8 h9 m1.le hj.le fun q q1 q2 q3 => by have := m3 q q1 q2; rw [q3, h4] at this; cases this
        have e2 : W.ρ t (j + 1) v = _ := T.set (i := j) hj h hq h10 (by simp [late, ble_dec, h9])
        simp only [Term.eval, op_add] at e2
        have := ih m m1.le m2
        rw [e2, e1]
        rcases hs with rfl | rfl | rfl | rfl <;> omega) hi hq
  refine next_turn ok (fun i => (W.ρ t i v + (2 ^ 32 - tM.eval (W.ρ t i) % 2 ^ 32)) % 2 ^ 32) (fun i => Nat.mod_lt _ (by decide)) fun {i j} b1 b2 b3 b4 b5 b6 e1 e2 => ?_
  have k1 : tM.eval (W.ρ t (i + 1)) = tM.eval (W.ρ t i) := by
    rw [one_eval hM.1, one_eval (ρ := W.ρ t i) hM.1]
    congr 1; funext _
    exact T.hold_ans hK.1 hK.2.1 (Nat.le_succ i) b2 fun m m1 m2 m3 => by
      obtain rfl : m = i := by omega
      rw [show (W.st t m).pc = G from b4] at m3
      rw [m3, hK.2.2.1] at h5; cases h5
  have k2 : tM.eval (W.ρ t i) = tM.eval (W.ρ t j) := by
    rw [one_eval hM.1, one_eval (ρ := W.ρ t j) hM.1]
    congr 1; funext _
    exact T.hold_ans hK.1 hK.2.1 b1 b2.le fun m m1 m2 m3 => by
      rcases Nat.lt_or_eq_of_le m1 with m1 | rfl
      · have := b6 m m1 (by omega); rw [show W.pc t m = K from m3, hK.2.2.1] at this; cases this
      · exact hK.2.2.2 (m3.symm.trans b3)
  have h0 := hne i b2 b4 b5
  rw [k2, e1] at h0
  change (W.ρ t j v + (2 ^ 32 - tM.eval (W.ρ t j) % 2 ^ 32)) % 2 ^ 32 < (W.ρ t (i + 1) v + (2 ^ 32 - tM.eval (W.ρ t (i + 1)) % 2 ^ 32)) % 2 ^ 32
  rw [k1, k2, e2]
  exact ne_grow hs (div (by omega) b3) (by rw [one_eval hM.1]; exact hM.2 _) h0
end World

/-! ## The text's -/

theorem loops_ok : loopOk 298 297 316 103072 2960 [(299, 317)] = true ∧ loopOk 445 444 484 104608 2960 [(446, 485)] = true ∧ loopOk 821 820 826 109729 128 [(822, 827)] = true ∧ loopOk 889 888 904 111010 1 [(890, 905)] = true ∧
    loopOk 915 914 970 111520 512 [(916, 971)] = true ∧ loopOk 1003 1002 1009 112289 1 [(1004, 1010)] = true ∧ loopOk 1017 1016 1037 112800 128 [(1018, 1038)] = true ∧ loopOk 5835 5834 6481 164000 1184 [(5836, 6482)] = true := by decide +kernel
theorem ne_loops : loopOk 1380 1379 1428 119969 1 [(1381, 1429)] = true ∧ loopOk 1705 1704 1951 125088 4 [(1706, 1952)] = true ∧ loopOk 2176 2175 2376 129440 2 [(2177, 2377)] = true ∧ loopOk 2514 2513 2625 133280 4 [(2515, 2626)] = true := by decide +kernel
/-- A branch on this condition, passed on the way to line `p`. -/
def passOk (p q r u : Nat) (c : Term) : Bool := decide (line q = (some (r, true), .bra u)) && Nat.ble (headOf p) q && Nat.blt q p && Nat.blt p tlen && (look (bankAt q) r).any fun d => sameT (strip d) c && d.avoids (ans q 0) (ans p 8)
theorem pass_ok {t : Thread k} {i p q r u : Nat} {c : Term} (ok : passOk p q r u c = true) (hi : i ≤ (W.runs t).length) (hp : W.pc t i = p) : c.eval (W.ρ t i) = 0 := by
  unfold passOk at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, ble_dec, blt_dec] at ok
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := ok
  obtain ⟨d, h5, h6⟩ := (Option.any_eq_true _ _).1 h5
  rw [Bool.and_eq_true] at h6
  rw [← sameT_eq h6.1, strip_eval]
  exact (W.way t).passed1 hi hp (h4.trans (by decide)) h2 h3 h1 h5 h6.2
/-- A branch back on this condition. -/
def backOk (G r H : Nat) (c : Term) : Bool := decide (line G = (some (r, true), .bra H)) && !Nat.beq (G + 1) H && (look (bankAt G) r).any fun d => sameT (strip d) c
theorem back_ok {t : Thread k} {i G r H : Nat} {c : Term} (ok : backOk G r H c = true) (hi : i < (W.runs t).length) (hp : W.pc t i = G) (hq : W.pc t (i + 1) = H) : c.eval (W.ρ t i) ≠ 0 := by
  unfold backOk at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_dec, decide_eq_false_iff_not] at ok
  obtain ⟨⟨h1, h2⟩, h3⟩ := ok
  obtain ⟨d, h3, h4⟩ := (Option.any_eq_true _ _).1 h3
  rw [← sameT_eq h4, strip_eval]
  exact (took_br hi hp h1 h3).1 (by rw [hq]; exact fun h => h2 h.symm)

theorem and_mul (e x m : Nat) (hm : m % 2 ^ e = 0) (he : e ≤ 32) : (x &&& m) % 2 ^ 32 % 2 ^ e = 0 := by
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 he), Nat.and_mod_two_pow, hm, Nat.and_zero]
theorem not_eq {a b : Nat} (h : (if a % 2 ^ 32 = b % 2 ^ 32 then 1 else 0) = 0) : a % 2 ^ 32 ≠ b % 2 ^ 32 := fun hc => by rw [ite_eq_left hc] at h; cases h
theorem not_ne {a b : Nat} (h : (if a % 2 ^ 32 ≠ b % 2 ^ 32 then 1 else 0) ≠ 0) : a % 2 ^ 32 ≠ b % 2 ^ 32 := by by_contra hc; rw [ite_eq_right (by simpa using hc)] at h; exact h rfl

theorem tests : backOk 316 209 298 (.binary (.setp .lt 32 false) (.binary (.add 32) (.var 103072) (.lit 2960)) (.var 2388)) = true ∧ backOk 484 349 445 (.binary (.setp .lt 32 false) (.binary (.add 32) (.var 104608) (.lit 2960)) (.var 2388)) = true ∧
    backOk 826 621 821 (.binary (.setp .lt 32 false) (.var 109729) (.lit 952)) = true ∧ backOk 904 677 889 (.binary (.setp .ne 32 false) (.binary (.add 32) (.var 111010) (.lit 1)) (.lit 0)) = true ∧
    backOk 970 720 915 (.binary (.setp .lt 32 false) (.binary (.add 32) (.var 111520) (.lit 256)) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.binary (.add 32) (.var 6804) (.lit 191)) (.lit 2863311531)) (.lit 7))) = true ∧
    backOk 1009 752 1003 (.binary (.setp .ne 32 false) (.binary (.add 32) (.var 112289) (.lit 1)) (.lit 0)) = true ∧
    backOk 1037 772 1017 (.binary (.setp .lt 32 false) (.binary (.add 32) (.var 112800) (.lit 64)) (.binary (.min 32 false) (.unary (.cvt 32 64 false) (.var 7948)) (.lit 17280))) = true ∧
    backOk 6481 5761 5835 (.binary (.setp .lt 32 false) (.binary (.add 32) (.var 164000) (.lit 1184)) (.binary (.shl 32) (.var 46500) (.lit 1))) = true := by decide +kernel
theorem ne_tests : backOk 1428 1093 1380 (.binary (.setp .ne 32 false) (.binary (.add 32) (.var 119969) (.lit 1)) (.binary (.shr 32 false) (.binary (.add 32) (.var 9895) (.lit 127)) (.lit 7))) = true ∧
    passOk 1951 1950 1480 1450 (.binary (.setp .eq 32 false) (.binary (.add 32) (.var 125088) (.lit 4)) (.binary (.and 32) (.binary (.shr 32 false) (.binary (.add 32) (.var 13213) (.lit 127)) (.lit 7)) (.lit 33554428))) = true ∧
    passOk 2376 2375 1821 1974 (.binary (.setp .eq 32 false) (.binary (.add 32) (.var 129440) (.lit 2)) (.binary (.and 32) (.binary (.shr 32 false) (.var 16964) (.lit 7)) (.lit 33554430))) = true ∧
    passOk 2625 2624 2015 2394 (.binary (.setp .eq 32 false) (.binary (.add 32) (.var 133280) (.lit 4)) (.binary (.and 32) (.binary (.shr 32 false) (.var 20092) (.lit 7)) (.lit 33554428))) = true := by decide +kernel
theorem begins_ok : sets 1704 1705 125088 (.lit 0) = true ∧ sets 2175 2176 129440 (.lit 0) = true ∧ sets 2513 2514 133280 (.lit 0) = true := by decide +kernel

/-- A count that may begin anywhere, and goes on while it is below half of all: past the first turn it grows. -/
def upto (x : Nat) : Nat := if x % 2 ^ 32 < 2 ^ 31 then x % 2 ^ 32 + 1 else 0
theorem upto_lt (x : Nat) : upto x < 2 ^ 32 := by unfold upto; split <;> omega
theorem upto_grow {a s B : Nat} (hs : 0 < s) (hs' : s < 2 ^ 31) (hB : B % 2 ^ 32 ≤ 2 ^ 31) (h : (if (a + s) % 2 ^ 32 % 2 ^ 32 < B % 2 ^ 32 then 1 else 0) ≠ 0) : upto a < upto ((a + s) % 2 ^ 32) := by
  have h : (a + s) % 2 ^ 32 % 2 ^ 32 < B % 2 ^ 32 := by by_contra hc; rw [ite_eq_right hc] at h; exact h rfl
  unfold upto
  rw [ite_eq_left (show (a + s) % 2 ^ 32 % 2 ^ 32 < 2 ^ 31 by omega)]
  split <;> omega
theorem ahead_grow {a c s B : Nat} (hs : 0 < s) (hB : B % 2 ^ 32 + s < 2 ^ 32) (h : (if (a + c) % 2 ^ 32 % 2 ^ 32 < B % 2 ^ 32 then 1 else 0) ≠ 0) : (a + c) % 2 ^ 32 < ((a + s) % 2 ^ 32 + c) % 2 ^ 32 := by
  have h : (a + c) % 2 ^ 32 % 2 ^ 32 < B % 2 ^ 32 := by by_contra hc; rw [ite_eq_right hc] at h; exact h rfl
  omega
theorem below_grow {a s B : Nat} (hs : 0 < s) (hB : B % 2 ^ 32 + s < 2 ^ 32) (h : (if a % 2 ^ 32 < B % 2 ^ 32 then 1 else 0) ≠ 0) : a % 2 ^ 32 < (a + s) % 2 ^ 32 % 2 ^ 32 := by
  have h : a % 2 ^ 32 < B % 2 ^ 32 := by by_contra hc; rw [ite_eq_right hc] at h; exact h rfl
  omega
theorem to_zero {a : Nat} (h : (if (a + 1) % 2 ^ 32 % 2 ^ 32 ≠ 0 % 2 ^ 32 then 1 else 0) ≠ 0) : a % 2 ^ 32 < (a + 1) % 2 ^ 32 % 2 ^ 32 := by
  have := not_ne h; omega
theorem third_lt (x : Nat) : (x % 2 ^ 32 * (2863311531 % 2 ^ 32) / 2 ^ 32 % 2 ^ 32 / 2 ^ 7) % 2 ^ 32 + 512 < 2 ^ 32 := by
  generalize x % 2 ^ 32 * (2863311531 % 2 ^ 32) / 2 ^ 32 = y
  omega

namespace World
/-- **The visits of the counting loops' heads.** -/
theorem count_loops (W : World k C) (t : Thread k) (hr : ∀ i < (W.runs t).length, (W.pc t i = 316 ∨ W.pc t i = 484 → W.ρ t i 2388 ≤ 17280) ∧ (W.pc t i = 6481 → W.ρ t i 46500 ≤ 17280)) :
    ∀ x ∈ [(298, 297), (445, 444), (821, 820), (889, 888), (915, 914), (1003, 1002), (1017, 1016), (5835, 5834), (1380, 1379), (1705, 1704), (2176, 2175), (2514, 2513)], cnt (W.st t) x.1 (W.runs t).length ≤ 2 ^ 32 * cnt (W.st t) x.2 (W.runs t).length := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := loops_ok
  obtain ⟨b1, b2, b3, b4⟩ := ne_loops
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := tests
  obtain ⟨d1, d2, d3, d4⟩ := ne_tests
  obtain ⟨f2, f3, f4⟩ := begins_ok
  have low (c : Nat) : ∀ x, (x + c) % 2 ^ 32 < 2 ^ 32 := fun x => Nat.mod_lt _ (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine loop_by a1 upto upto_lt fun i hi h1 h2 => ?_
    have h := back_ok c1 hi h1 h2
    have := (hr i hi).1 (.inl h1)
    simp only [Term.eval, op_lt, op_add] at h
    exact upto_grow (by decide) (by decide) (by omega) h
  · refine loop_by a2 upto upto_lt fun i hi h1 h2 => ?_
    have h := back_ok c2 hi h1 h2
    have := (hr i hi).1 (.inr h1)
    simp only [Term.eval, op_lt, op_add] at h
    exact upto_grow (by decide) (by decide) (by omega) h
  · refine loop_by a3 (· % 2 ^ 32) (low 0) fun i hi h1 h2 => ?_
    have h := back_ok c3 hi h1 h2
    simp only [Term.eval, op_lt] at h
    exact below_grow (by decide) (by decide) h
  · refine loop_by a4 (· % 2 ^ 32) (low 0) fun i hi h1 h2 => ?_
    have h := back_ok c4 hi h1 h2
    simp only [Term.eval, op_ne, op_add] at h
    exact to_zero h
  · refine loop_by a5 (fun x => (x + 256) % 2 ^ 32) (low 256) fun i hi h1 h2 => ?_
    have h := back_ok c5 hi h1 h2
    simp only [Term.eval, op_lt, op_add, op_shr _ _ _ (show 7 ≤ 32 by decide) (show 7 < 2 ^ 32 by decide), op_hi] at h
    exact ahead_grow (by decide) (third_lt _) h
  · refine loop_by a6 (· % 2 ^ 32) (low 0) fun i hi h1 h2 => ?_
    have h := back_ok c6 hi h1 h2
    simp only [Term.eval, op_ne, op_add] at h
    exact to_zero h
  · refine loop_by a7 (fun x => (x + 64) % 2 ^ 32) (low 64) fun i hi h1 h2 => ?_
    have h := back_ok c7 hi h1 h2
    simp only [Term.eval, op_lt, op_add, op_min] at h
    exact ahead_grow (by decide) (by omega) h
  · refine loop_by a8 upto upto_lt fun i hi h1 h2 => ?_
    have h := back_ok c8 hi h1 h2
    have := (hr i hi).2 h1
    simp only [Term.eval, op_lt, op_add, op_shl _ _ _ (show 1 ≤ 32 by decide) (show 1 < 2 ^ 32 by decide)] at h
    exact upto_grow (by decide) (by decide) (by omega) h
  · refine loop_ne (K := 1224) (j0 := 3) (tM := .binary (.shr 32 false) (.binary (.add 32) (.var 9895) (.lit 127)) (.lit 7)) b1 (by decide) ⟨by decide, fun _ => Nat.mod_one _⟩ (by decide) (fun i hi h1 h2 => Nat.mod_one _) fun i hi h1 h2 => ?_
    have := back_ok d1 hi h1 h2
    simp only [Term.eval, op_ne] at this ⊢
    have := not_ne this; rwa [op_add 32 _ 1, Nat.mod_mod] at this
  · refine loop_ne (K := 1639) (j0 := 1) (tM := .binary (.and 32) (.binary (.shr 32 false) (.binary (.add 32) (.var 13213) (.lit 127)) (.lit 7)) (.lit 33554428)) b2 (by decide) ⟨by decide, fun y => ?_⟩ (by decide) (fun i hi h1 h2 => ?_) fun i hi h1 h2 => ?_
    · exact and_mul 2 _ 33554428 (by decide) (by decide)
    · rw [(W.way t).set (i := i) hi h1 h2 f2 rfl]; rfl
    · have := pass_ok d2 hi.le h1
      simp only [Term.eval, op_eq] at this ⊢
      have := not_eq this; rwa [op_add 32 _ 4, Nat.mod_mod] at this
  · refine loop_ne (K := 2108) (j0 := 0) (tM := .binary (.and 32) (.binary (.shr 32 false) (.var 16964) (.lit 7)) (.lit 33554430)) b3 (by decide) ⟨by decide, fun y => ?_⟩ (by decide) (fun i hi h1 h2 => ?_) fun i hi h1 h2 => ?_
    · exact and_mul 1 _ 33554430 (by decide) (by decide)
    · rw [(W.way t).set (i := i) hi h1 h2 f3 rfl]; rfl
    · have := pass_ok d3 hi.le h1
      simp only [Term.eval, op_eq] at this ⊢
      have := not_eq this; rwa [op_add 32 _ 2, Nat.mod_mod] at this
  · refine loop_ne (K := 2499) (j0 := 0) (tM := .binary (.and 32) (.binary (.shr 32 false) (.var 20092) (.lit 7)) (.lit 33554428)) b4 (by decide) ⟨by decide, fun y => ?_⟩ (by decide) (fun i hi h1 h2 => ?_) fun i hi h1 h2 => ?_
    · exact and_mul 2 _ 33554428 (by decide) (by decide)
    · rw [(W.way t).set (i := i) hi h1 h2 f4 rfl]; rfl
    · have := pass_ok d4 hi.le h1
      simp only [Term.eval, op_eq] at this ⊢
      have := not_eq this; rwa [op_add 32 _ 4, Nat.mod_mod] at this
end World
end Lachesis.MegaMoeEightGpus
