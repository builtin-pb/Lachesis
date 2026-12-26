import Kernels.MegaMoe.Short1
import Kernels.MegaMoe.Late

/-! # The loops that count -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem lt_grow {a s C : Nat} (h : (if a % 2 ^ 32 < C % 2 ^ 32 then 1 else 0) ≠ 0) (hs : 0 < s) (hC : C + s < 2 ^ 32) : a % 2 ^ 32 < (a + s) % 2 ^ 32 % 2 ^ 32 := by
  have : a % 2 ^ 32 < C % 2 ^ 32 := by by_contra hc; rw [ite_eq_right hc] at h; exact h rfl
  omega
/-- Towards a number `M` that is met before the count wraps. -/
theorem ne_grow {a s M : Nat} (hs : s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 8) (ha : a % s = 0) (hM : M % s = 0) (h : (a + s) % 2 ^ 32 ≠ M % 2 ^ 32) :
    (a + (2 ^ 32 - M % 2 ^ 32)) % 2 ^ 32 < ((a + s) % 2 ^ 32 + (2 ^ 32 - M % 2 ^ 32)) % 2 ^ 32 := by
  rcases hs with rfl | rfl | rfl | rfl <;> omega

/-- The shape of a loop: its head, the line before it, the line that leads back, its lines, its count and the step. -/
def loopOk (H F G v s : Nat) (D : List (Nat × Nat)) : Bool :=
  domOk H D && decide (predT H = [F, G]) && (cutOf H).isSome && !within D H && within D G && Nat.blt H len && Nat.blt 0 H && decide (headOfVar v = some H) && Nat.ble 100000 v && sets G H v (.binary (.add 32) (.var v) (.lit s))

namespace World
/-- A loop's count in the next turn. -/
theorem next_turn {H F G v s : Nat} {D : List (Nat × Nat)} (ok : loopOk H F G v s D = true) {t : Thread k} (g : Nat → Nat) (hg : ∀ i, g i < 2 ^ 32)
    (again : ∀ {i j}, j ≤ i → i < (W.runs t).length → W.pc t j = H → W.pc t i = G → W.pc t (i + 1) = H → (∀ m, j < m → m ≤ i → within D (W.pc t m) = true) → W.ρ t i v = W.ρ t j v → W.ρ t (i + 1) v = (W.ρ t j v + s) % 2 ^ 32 → g j < g (i + 1)) :
    cnt (W.st t) H (W.runs t).length ≤ 2 ^ 32 * cnt (W.st t) F (W.runs t).length := by
  unfold loopOk at ok
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, blt_dec, ble_dec] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := ok
  have T := W.way t
  refine T.turns h1 h2 ⟨h3, h4, h5, h6, h7⟩ g (fun i _ _ => hg i) (fun {i j} b1 b2 b3 b4 b5 b6 => ?_) le_rfl
  have e1 : W.ρ t i v = W.ρ t j v := T.same h8 h9 b1 (by omega) fun m m1 m2 m3 => by have := b6 m m1 m2; rw [m3, h4] at this; cases this
  have e2 : W.ρ t (i + 1) v = _ := T.set (i := i) (by omega) b4 b5 h10 (by simp [late, ble_dec, h9])
  simp only [Term.eval, op_add] at e2
  exact again b1 (by omega) b3 b4 b5 b6 e1 (by rw [e2, e1])

/-- A loop that goes round while its count is below `B`. -/
theorem loop_lt {H F G v s B r : Nat} {D : List (Nat × Nat)} (ok : loopOk H F G v s D = true) (hl : line G = (some (r, true), .bra H))
    (hc : ((look (bankAt G) r).any fun c => sameT (strip c) (.binary (.setp .lt 32 false) (.var v) (.lit B))) = true) (h : G + 1 ≠ H ∧ 0 < s ∧ B + s < 2 ^ 32) {t : Thread k} :
    cnt (W.st t) H (W.runs t).length ≤ 2 ^ 32 * cnt (W.st t) F (W.runs t).length := by
  refine next_turn ok (fun i => W.ρ t i v % 2 ^ 32) (fun i => Nat.mod_lt _ (by decide)) fun {i j} b1 b2 b3 b4 b5 b6 e1 e2 => ?_
  obtain ⟨c, h1, h2⟩ := (Option.any_eq_true _ _).1 hc
  have h3 := (took_br b2 b4 hl h1).1 (by rw [b5]; exact h.1.symm)
  rw [← strip_eval, sameT_eq h2] at h3
  simp only [Term.eval, op_lt, e1] at h3
  change _ < W.ρ t (i + 1) v % 2 ^ 32
  rw [e2]
  exact lt_grow h3 h.2.1 h.2.2

/-- A loop that goes round until its count is a number `tM`, which rests on what line `K` gave. -/
theorem loop_ne {H F G v s K j0 : Nat} {tM : Term} {D : List (Nat × Nat)} (ok : loopOk H F G v s D = true) (hs : s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 8) (hM : only (ans K j0) tM = true ∧ ∀ y, tM.eval (fun _ => y) % s = 0) (hK : j0 < 8 ∧ K < len ∧ within D K = false ∧ K ≠ H) {t : Thread k}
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
      · obtain ⟨m, m1, m2, m3⟩ := T.since_dom h1 hj.le (h.symm ▸ h5 : within D (W.pc t j) = true) (T.pc_lt hj)
        have e1 : W.ρ t j v = W.ρ t m v := T.same h8 h9 m1.le hj.le fun q q1 q2 q3 => by have := m3 q q1 q2; rw [q3, h4] at this; cases this
        have e2 : W.ρ t (j + 1) v = _ := T.set (i := j) hj h hq h10 (by simp [late, ble_dec, h9])
        simp only [Term.eval, op_add] at e2
        have := ih m m1.le m2
        rw [e2, e1]
        rcases hs with rfl | rfl | rfl | rfl <;> omega) hi hq
  refine next_turn ok (fun i => (W.ρ t i v + (2 ^ 32 - tM.eval (W.ρ t i) % 2 ^ 32)) % 2 ^ 32) (fun i => Nat.mod_lt _ (by decide)) fun {i j} b1 b2 b3 b4 b5 b6 e1 e2 => ?_
  have k1 : tM.eval (W.ρ t (i + 1)) = tM.eval (W.ρ t i) := by
    rw [only_eval hM.1, only_eval (ρ := W.ρ t i) hM.1]
    congr 1; funext _
    exact T.hold_ans hK.1 hK.2.1 (Nat.le_succ i) b2 fun m m1 m2 m3 => by
      obtain rfl : m = i := by omega
      rw [show (W.st t m).pc = G from b4] at m3
      rw [m3, hK.2.2.1] at h5; cases h5
  have k2 : tM.eval (W.ρ t i) = tM.eval (W.ρ t j) := by
    rw [only_eval hM.1, only_eval (ρ := W.ρ t j) hM.1]
    congr 1; funext _
    exact T.hold_ans hK.1 hK.2.1 b1 b2.le fun m m1 m2 m3 => by
      rcases Nat.lt_or_eq_of_le m1 with m1 | rfl
      · have := b6 m m1 (by omega); rw [show W.pc t m = K from m3, hK.2.2.1] at this; cases this
      · exact hK.2.2.2 (m3.symm.trans b3)
  have h0 := hne i b2 b4 b5
  rw [k2, e1] at h0
  change (W.ρ t j v + (2 ^ 32 - tM.eval (W.ρ t j) % 2 ^ 32)) % 2 ^ 32 < (W.ρ t (i + 1) v + (2 ^ 32 - tM.eval (W.ρ t (i + 1)) % 2 ^ 32)) % 2 ^ 32
  rw [k1, k2, e2]
  exact ne_grow hs (div (by omega) b3) (by rw [only_eval hM.1]; exact hM.2 _) h0
end World

/-! ## The text's -/

theorem lt_loops : loopOk 608 607 613 108961 128 [(609, 614)] = true ∧ loopOk 3590 3589 3611 144546 32 [(3591, 3612)] = true ∧ loopOk 4223 4222 4245 148384 32 [(4224, 4246)] = true ∧ loopOk 4862 4861 4884 152224 32 [(4863, 4885)] = true := by decide +kernel
theorem ne_loops : loopOk 911 910 965 114341 4 [(912, 966)] = true ∧ loopOk 1040 1039 1076 115618 8 [(1041, 1077)] = true ∧ loopOk 1472 1471 1533 123809 1 [(1473, 1534)] = true ∧
    loopOk 1753 1752 1916 128418 4 [(1754, 1917)] = true ∧ loopOk 2130 2129 2330 132001 2 [(2131, 2331)] = true ∧ loopOk 2468 2467 2579 135840 4 [(2469, 2580)] = true := by decide +kernel
/-- A branch on this condition, passed on the way to line `p`. -/
def passOk (p q r u : Nat) (c : Term) : Bool := decide (line q = (some (r, true), .bra u)) && Nat.ble (headOf p) q && Nat.blt q p && Nat.blt p len && (look (bankAt q) r).any fun d => sameT (strip d) c && d.avoids (ans q 0) (ans p 8)
theorem pass_ok {t : Thread k} {i p q r u : Nat} {c : Term} (ok : passOk p q r u c = true) (hi : i ≤ (W.runs t).length) (hp : W.pc t i = p) : c.eval (W.ρ t i) = 0 := by
  unfold passOk at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, ble_dec, blt_dec] at ok
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := ok
  obtain ⟨d, h5, h6⟩ := (Option.any_eq_true _ _).1 h5
  rw [Bool.and_eq_true] at h6
  rw [← sameT_eq h6.1, strip_eval]
  exact (W.way t).passed1 hi hp h4 h2 h3 h1 h5 h6.2
/-- A branch back on this condition. -/
def backOk (G r H : Nat) (c : Term) : Bool := decide (line G = (some (r, true), .bra H)) && !Nat.beq (G + 1) H && (look (bankAt G) r).any fun d => sameT (strip d) c
theorem back_ok {t : Thread k} {i G r H : Nat} {c : Term} (ok : backOk G r H c = true) (hi : i < (W.runs t).length) (hp : W.pc t i = G) (hq : W.pc t (i + 1) = H) : c.eval (W.ρ t i) ≠ 0 := by
  unfold backOk at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_dec, decide_eq_false_iff_not] at ok
  obtain ⟨⟨h1, h2⟩, h3⟩ := ok
  obtain ⟨d, h3, h4⟩ := (Option.any_eq_true _ _).1 h3
  rw [← sameT_eq h4, strip_eval]
  exact (took_br hi hp h1 h3).1 (by rw [hq]; exact fun h => h2 h.symm)

/-- A count that begins below zero, by a multiple of its step. -/
def negOk (F H v m : Nat) : Bool := (edge F H).any fun (w, u) => Nat.beq w v && match u with | some u => (match strip u with | .unary (.neg 32) (.binary (.and 32) _ (.lit m')) => Nat.beq m' m | _ => false) | none => false
theorem and_mul (e x m : Nat) (hm : m % 2 ^ e = 0) (he : e ≤ 32) : (x &&& m) % 2 ^ 32 % 2 ^ e = 0 := by
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 he), Nat.and_mod_two_pow, hm, Nat.and_zero]
theorem neg_ok {t : Thread k} {i F H v m e : Nat} (ok : negOk F H v m = true) (hm : m % 2 ^ e = 0) (he : e ≤ 32) (hi : i < (W.runs t).length) (hp : W.pc t i = F) (hq : W.pc t (i + 1) = H) : W.ρ t (i + 1) v % 2 ^ e = 0 := by
  obtain ⟨⟨w, u⟩, h1, h2⟩ := List.any_eq_true.1 ok
  simp only [Bool.and_eq_true, beq_dec, decide_eq_true_eq] at h2
  obtain ⟨rfl, h2⟩ := h2
  cases u with
  | none => cases h2
  | some u =>
    simp only at h2
    rw [(W.way t).enters' hi hp hq rfl h1, ← strip_eval]
    split at h2
    · rename_i x m' h3
      rw [decide_eq_true_eq] at h2; subst h2
      rw [h3]
      simp only [Term.eval, op_and]
      have h4 := and_mul e (x.eval (bump F (W.st t (i + 1)) (W.ρ t i))) m' hm he
      have h5 := Nat.mod_lt (x.eval (bump F (W.st t (i + 1)) (W.ρ t i)) &&& m') (show 0 < 2 ^ 32 by decide)
      generalize (x.eval (bump F (W.st t (i + 1)) (W.ρ t i)) &&& m') % 2 ^ 32 = z at *
      rw [op_neg _ _ h5, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 he)]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (Nat.pow_dvd_pow 2 he) (Nat.dvd_of_mod_eq_zero h4))
    · cases h2

theorem tests : backOk 965 724 911 (.binary (.setp .ne 32 false) (.binary (.add 32) (.var 114341) (.lit 4)) (.lit 0)) = true ∧ backOk 1076 803 1040 (.binary (.setp .ne 32 false) (.binary (.add 32) (.var 115618) (.lit 8)) (.lit 0)) = true ∧
    backOk 1533 1172 1472 (.binary (.setp .ne 32 false) (.binary (.add 32) (.var 123809) (.lit 1)) (.binary (.shr 32 false) (.binary (.add 32) (.var 11143) (.lit 127)) (.lit 7))) = true ∧
    passOk 1916 1915 1461 1555 (.binary (.setp .eq 32 false) (.binary (.add 32) (.var 128418) (.lit 4)) (.binary (.and 32) (.binary (.shr 32 false) (.binary (.add 32) (.var 13613) (.lit 127)) (.lit 7)) (.lit 33554428))) = true ∧
    passOk 2330 2329 1788 1941 (.binary (.setp .eq 32 false) (.binary (.add 32) (.var 132001) (.lit 2)) (.binary (.and 32) (.binary (.shr 32 false) (.var 16700) (.lit 7)) (.lit 33554430))) = true ∧
    passOk 2579 2578 1982 2348 (.binary (.setp .eq 32 false) (.binary (.add 32) (.var 135840) (.lit 4)) (.binary (.and 32) (.binary (.shr 32 false) (.var 19724) (.lit 7)) (.lit 33554428))) = true := by decide +kernel
theorem begins_ok : negOk 910 911 114341 67108860 = true ∧ negOk 1039 1040 115618 268435448 = true ∧ sets 1752 1753 128418 (.lit 0) = true ∧ sets 2129 2130 132001 (.lit 0) = true ∧ sets 2467 2468 135840 (.lit 0) = true := by decide +kernel

theorem not_eq {a b : Nat} (h : (if a % 2 ^ 32 = b % 2 ^ 32 then 1 else 0) = 0) : a % 2 ^ 32 ≠ b % 2 ^ 32 := fun hc => by rw [ite_eq_left hc] at h; cases h
theorem not_ne {a b : Nat} (h : (if a % 2 ^ 32 ≠ b % 2 ^ 32 then 1 else 0) ≠ 0) : a % 2 ^ 32 ≠ b % 2 ^ 32 := by by_contra hc; rw [ite_eq_right (by simpa using hc)] at h; exact h rfl

namespace World
/-- **The visits of the counting loops' heads.** -/
theorem count_loops (W : World k d C) (t : Thread k) : ∀ x ∈ [(608, 607), (3590, 3589), (4223, 4222), (4862, 4861), (911, 910), (1040, 1039), (1472, 1471), (1753, 1752), (2130, 2129), (2468, 2467)], cnt (W.st t) x.1 (W.runs t).length ≤ 2 ^ 32 * cnt (W.st t) x.2 (W.runs t).length := by
  obtain ⟨a1, a2, a3, a4⟩ := lt_loops
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ne_loops
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := tests
  obtain ⟨f1, f2, f4, f5, f6⟩ := begins_ok
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact loop_lt (B := 952) (r := 456) a1 (by decide +kernel) (by decide +kernel) (by decide)
  · exact loop_lt (B := 8) (r := 3024) a2 (by decide +kernel) (by decide +kernel) (by decide)
  · exact loop_lt (B := 8) (r := 3711) a3 (by decide +kernel) (by decide +kernel) (by decide)
  · exact loop_lt (B := 8) (r := 4402) a4 (by decide +kernel) (by decide +kernel) (by decide)
  · refine loop_ne (K := 0) (j0 := 0) (tM := .lit 0) b1 (by decide) ⟨rfl, fun _ => rfl⟩ (by decide) (fun i hi h1 h2 => neg_ok (m := 67108860) (e := 2) f1 (by decide) (by decide) hi h1 h2) fun i hi h1 h2 => ?_
    have := back_ok c1 hi h1 h2
    simp only [Term.eval, op_ne, op_add] at this ⊢
    have := not_ne this; rwa [Nat.mod_mod] at this
  · refine loop_ne (K := 0) (j0 := 0) (tM := .lit 0) b2 (by decide) ⟨rfl, fun _ => rfl⟩ (by decide) (fun i hi h1 h2 => neg_ok (m := 268435448) (e := 3) f2 (by decide) (by decide) hi h1 h2) fun i hi h1 h2 => ?_
    have := back_ok c2 hi h1 h2
    simp only [Term.eval, op_ne, op_add] at this ⊢
    have := not_ne this; rwa [Nat.mod_mod] at this
  · refine loop_ne (K := 1380) (j0 := 3) (tM := .binary (.shr 32 false) (.binary (.add 32) (.var 11143) (.lit 127)) (.lit 7)) b3 (by decide) ⟨by decide, fun _ => Nat.mod_one _⟩ (by decide) (fun i hi h1 h2 => Nat.mod_one _) fun i hi h1 h2 => ?_
    have := back_ok c3 hi h1 h2
    simp only [Term.eval, op_ne] at this ⊢
    have := not_ne this; rwa [op_add 32 _ 1, Nat.mod_mod] at this
  · refine loop_ne (K := 1689) (j0 := 1) (tM := .binary (.and 32) (.binary (.shr 32 false) (.binary (.add 32) (.var 13613) (.lit 127)) (.lit 7)) (.lit 33554428)) b4 (by decide) ⟨by decide, fun y => ?_⟩ (by decide) (fun i hi h1 h2 => ?_) fun i hi h1 h2 => ?_
    · exact and_mul 2 _ 33554428 (by decide) (by decide)
    · rw [(W.way t).set (i := i) hi h1 h2 f4 rfl]; rfl
    · have := pass_ok c4 hi.le h1
      simp only [Term.eval, op_eq] at this ⊢
      have := not_eq this; rwa [op_add 32 _ 4, Nat.mod_mod] at this
  · refine loop_ne (K := 2075) (j0 := 0) (tM := .binary (.and 32) (.binary (.shr 32 false) (.var 16700) (.lit 7)) (.lit 33554430)) b5 (by decide) ⟨by decide, fun y => ?_⟩ (by decide) (fun i hi h1 h2 => ?_) fun i hi h1 h2 => ?_
    · exact and_mul 1 _ 33554430 (by decide) (by decide)
    · rw [(W.way t).set (i := i) hi h1 h2 f5 rfl]; rfl
    · have := pass_ok c5 hi.le h1
      simp only [Term.eval, op_eq] at this ⊢
      have := not_eq this; rwa [op_add 32 _ 2, Nat.mod_mod] at this
  · refine loop_ne (K := 2453) (j0 := 0) (tM := .binary (.and 32) (.binary (.shr 32 false) (.var 19724) (.lit 7)) (.lit 33554428)) b6 (by decide) ⟨by decide, fun y => ?_⟩ (by decide) (fun i hi h1 h2 => ?_) fun i hi h1 h2 => ?_
    · exact and_mul 2 _ 33554428 (by decide) (by decide)
    · rw [(W.way t).set (i := i) hi h1 h2 f6 rfl]; rfl
    · have := pass_ok c6 hi.le h1
      simp only [Term.eval, op_eq] at this ⊢
      have := not_eq this; rwa [op_add 32 _ 4, Nat.mod_mod] at this
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.count_loops
