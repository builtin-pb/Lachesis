import Kernels.MegaMoe.GateT

/-!
# A scheduler's lane goes through its rounds as the text has it

At each head of a block of its loop: what it has drawn, and what its numbers say of it. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv Gate

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- How the text writes the rounds of first tasks still to come: -1 when these have run out. -/
def enc : Option Nat → Nat | none => 4294967295 | some n => n
/-- What is to come after a second task. -/
def goOn : Option Nat → Option Nat | none => none | some _ => some 1

theorem _root_.Lachesis.MegaMoe.Gate.Did.low {B h : Nat} (hB : B ≤ 88) {φ : Option Nat} {l : List Draw} (D : Did B h φ l) : ∀ n, φ = some n → n ≤ 11 := by
  induction D with
  | start => intro n h; cases h; unfold warm; split <;> omega
  | first _ _ ih => intro n h; cases h; have := ih _ rfl; omega
  | second => intro n h; cases h; decide
  | _ => intro n h; cases h
theorem _root_.Lachesis.MegaMoe.Gate.Did.next {B h : Nat} {φ : Option Nat} {l d : List Draw} {c : Nat} (D : Did B h φ l) (hφ : φ = some 0 ∨ φ = none) (T : Turn B h true d (some c)) : Did B h (goOn φ) (l ++ d) := by
  rcases hφ with rfl | rfl
  · exact .second D T
  · exact .seconds D T

/-- The heads at which something is said. -/
def told_ : List Nat := [1264, 1288, 1310, 1317, 1360, 2580, 2591, 2613, 2620, 2671, 2678, 2692]

namespace World
/-- **What a scheduler's lane has drawn at head `q`**, and what its numbers say. -/
structure Drawn (W : World k d C) (t : Thread k) (B q i : Nat) : Prop where
  s1264 : q = 1264 → ∃ φ, Did B (home t) φ (tickets W t i) ∧ W.ρ t i 119712 = enc φ ∧ W.ρ t i 119714 = enc φ
  s1288 : q = 1288 → ∃ n, Did B (home t) (some (n + 1)) (tickets W t i) ∧ W.ρ t i 119712 = n + 1
  s1310 : q = 1310 → ∃ n l a, Did B (home t) (some (n + 1)) l ∧ tickets W t i = l ++ [(false, home t, a)] ∧ 8 * B ≤ a ∧ 148 ≤ 16 * B ∧ W.ρ t i 119712 = n + 1
  s1317 : q = 1317 → ∃ n, W.ρ t i 119712 = n + 1 ∧ (W.ρ t i 120482 = 0 ∧ Did B (home t) (some n) (tickets W t i) ∨ W.ρ t i 120482 = 1 ∧ Did B (home t) none (tickets W t i))
  s1360 : q = 1360 → ∃ n, W.ρ t i 119712 = n + 1 ∧ Did B (home t) (some n) (tickets W t i)
  s2580 : q = 2580 ∨ q = 2591 → ∃ φ, (φ = some 0 ∨ φ = none) ∧ Did B (home t) φ (tickets W t i) ∧ W.ρ t i 137122 = enc φ
  s2613 : q = 2613 → ∃ φ l a, (φ = some 0 ∨ φ = none) ∧ Did B (home t) φ l ∧ tickets W t i = l ++ [(true, home t, a)] ∧ 4 * B ≤ a ∧ 148 ≤ 8 * B ∧ W.ρ t i 137122 = enc φ
  s2620 : q = 2620 → W.ρ t i 137888 = 1 ∧ Rest B (home t) (tickets W t i) none ∨ W.ρ t i 137888 = 0 ∧ ∃ φ c, Did B (home t) (goOn φ) (tickets W t i) ∧ Rest B (home t) (tickets W t i) (some c) ∧ W.ρ t i 137890 = c / 4 ∧ W.ρ t i 137122 = enc φ ∧ (φ = some 0 ∨ φ = none)
  s2671 : q = 2671 → ∃ φ c, Did B (home t) (goOn φ) (tickets W t i) ∧ Rest B (home t) (tickets W t i) (some c) ∧ W.ρ t i 137890 = c / 4 ∧ W.ρ t i 137122 = enc φ ∧ (φ = some 0 ∨ φ = none)
  s2678 : q = 2678 → W.ρ t i 138405 = 1 ∧ Rest B (home t) (tickets W t i) none ∨ W.ρ t i 138405 = 0 ∧ ∃ φ, Did B (home t) φ (tickets W t i) ∧ W.ρ t i 138406 = enc φ
  s2692 : q = 2692 → ∃ φ, Did B (home t) φ (tickets W t i) ∧ W.ρ t i 138406 = enc φ
  other : q ∉ told_ → (2700 ≤ q → Rest B (home t) (tickets W t i) none) ∧ (q < 2700 → tickets W t i = [])

/-- The other heads are come to from others, or from the loop's end. -/
theorem others_ok : ((List.range len).all fun q => (cutOf q).isNone || told_.any (Nat.beq q) || (predR 14 q).all fun p =>
    (List.range (p + 1 - headOf p)).all (fun j => quiet (headOf p + j)) && (Nat.beq p 2678 && Nat.beq q 2700 || !told_.any (Nat.beq (headOf p)) && (Nat.ble 2700 (headOf p) == Nat.ble 2700 q))) = true := by decide +kernel
theorem quiet_ok : ([(1263, 1228), (1276, 1264), (1285, 1264), (1287, 1264), (1318, 1317), (1350, 1317), (1359, 1317), (1366, 1360), (2588, 2580), (2590, 2580), (2629, 2620), (2661, 2620), (2670, 2620), (2677, 2671), (2678, 2678), (2680, 2678), (2691, 2678), (2699, 2692)].all fun (p, q) => Nat.beq (headOf p) q && (List.range (p + 1 - q)).all fun j => quiet (q + j)) = true := by decide +kernel
theorem one_ok : ([(1298, 1288, 1289), (1307, 1288, 1289), (1309, 1288, 1289), (1316, 1310, 1310), (2601, 2591, 2592), (2610, 2591, 2592), (2612, 2591, 2592), (2619, 2613, 2613)].all fun (p, q, D) => Nat.beq (headOf p) q && (List.range (p + 1 - q)).all fun j => Nat.beq (q + j) D || quiet (q + j)) = true := by decide +kernel
theorem preds_ok : predT 1264 = [1263, 2699] ∧ predT 1288 = [1285, 1287] ∧ predT 1310 = [1307, 1309] ∧ predT 1317 = [1298, 1316] ∧ predT 1360 = [1350, 1359] ∧ predT 2580 = [1276, 1318] ∧ predT 2591 = [2588, 2590] ∧ predT 2613 = [2610, 2612] ∧ predT 2620 = [2601, 2619] ∧ predT 2671 = [2661, 2670] ∧ predT 2678 = [1366, 2629, 2677] ∧ predT 2692 = [2680, 2691] := by decide +kernel
theorem edge1264 : ((119712, some (Term.var 10036)) ∈ edge 1263 1264 ∧ (119714, some (Term.unary .mov (.var 10036))) ∈ edge 1263 1264) ∧ (119712, some (Term.unary .mov (.var 138406))) ∈ edge 2699 1264 ∧ (119714, some (Term.var 138406)) ∈ edge 2699 1264 := by decide +kernel
theorem edge2580 : (137122, some (Term.var 119714)) ∈ edge 1276 2580 ∧ (137122, some (Term.lit 4294967295)) ∈ edge 1318 2580 := by decide +kernel
theorem edge2678a : (138406, some (Term.binary (.add 32) (.var 119712) (.lit 4294967295))) ∈ edge 1366 2678 ∧ (138405, some (Term.lit 0)) ∈ edge 1366 2678 := by decide +kernel
theorem edge2678b : (138406, some (Term.var 137122)) ∈ edge 2629 2678 ∧ (138405, some (Term.lit 1)) ∈ edge 2629 2678 := by decide +kernel
theorem edge2678c : (138406, some (Term.ternary .selp (.lit 4294967295) (.lit 1) (.binary (.setp .eq 32 false) (.var 137122) (.lit 4294967295)))) ∈ edge 2677 2678 ∧ (138405, some (Term.var 21520)) ∈ edge 2677 2678 := by decide +kernel
def lessT : Term := .binary (.setp .lt 32 false) (.binary (.add 32) (.var 119712) (.lit 1)) (.lit 2)
def goodT (S c m : Nat) : Term := .binary (.or 1) (.binary (.setp .lt 32 false) (.var (ans S 0)) (.binary (.shl 32) (.var 9804) (.lit c))) (.binary (.setp .lt 32 false) (.binary (.shl 32) (.var 9804) (.lit m)) (.lit 148))
set_option synthInstance.maxHeartbeats 400000 in
theorem brs_ok : (line 1276 = (some (959, true), .bra 2580) ∧ look (bankAt 1276) 959 = some lessT) ∧ (line 1298 = (some (978, true), .bra 1317) ∧ look (bankAt 1298) 978 = some (goodT 1289 3 4)) ∧ (line 1318 = (some (973, true), .bra 2580) ∧ look (bankAt 1318) 973 = some (.var 120482)) ∧
    (line 2601 = (some (2001, true), .bra 2620) ∧ look (bankAt 2601) 2001 = some (goodT 2592 2 3)) ∧ (line 2629 = (some (1994, true), .bra 2678) ∧ look (bankAt 2629) 1994 = some (.var 137888)) ∧ (line 2678 = (some (1042, true), .bra 2700) ∧ look (bankAt 2678) 1042 = some (.var 138405)) := by decide +kernel

/-- The test of a ticket, in numbers. -/
theorem good_num {ρ : Valuation} {B S c m : Nat} (h : ρ 9804 = B) (hB : B ≤ 88) (hc : c ≤ 4) (hm : m ≤ 4) : ((goodT S c m).eval ρ ≠ 0 ↔ ρ (ans S 0) % 2 ^ 32 < B * 2 ^ c ∨ B * 2 ^ m < 148) := by
  have e1 : B * 2 ^ c ≤ 1408 := (Nat.mul_le_mul hB (Nat.pow_le_pow_right (by decide) hc)).trans (by decide)
  have e2 : B * 2 ^ m ≤ 1408 := (Nat.mul_le_mul hB (Nat.pow_le_pow_right (by decide) hm)).trans (by decide)
  simp only [goodT, Term.eval, op_or, op_lt, op_shl _ _ _ (show c ≤ 32 by omega) (show c < 2 ^ 32 by omega), op_shl _ _ _ (show m ≤ 32 by omega) (show m < 2 ^ 32 by omega), h]
  rw [Nat.mod_eq_of_lt (show B * 2 ^ c < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show B * 2 ^ c < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show B * 2 ^ m < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show B * 2 ^ m < 2 ^ 32 by omega), show 148 % 2 ^ 32 = 148 from rfl]
  by_cases h1 : ρ (ans S 0) % 2 ^ 32 < B * 2 ^ c <;> by_cases h2 : B * 2 ^ m < 148 <;> simp only [h1, h2, ite_true, ite_false, true_or, or_true, or_false, iff_true, iff_false] <;> decide

/-- What a step into head `q` from line `p` may use. -/
structure Into (W : World k d C) (t : Thread k) (B p q i : Nat) : Prop where
  lt : i < (W.runs t).length
  past : W.Past t (i + 1)
  here : W.pc t i = p
  next : W.pc t (i + 1) = q
  low : B ≤ 88
  sum : within [(1214, 1367), (2580, 2700)] p = true → W.ρ t i 9804 = B
  back : Back W t i p (headOf p)
  drawn : Drawn W t B (headOf p) (i - (p - headOf p))

variable {t : Thread k} {B i : Nat}

theorem quiet_at {p q : Nat} (h : (p, q) ∈ [(1263, 1228), (1276, 1264), (1285, 1264), (1287, 1264), (1318, 1317), (1350, 1317), (1359, 1317), (1366, 1360), (2588, 2580), (2590, 2580), (2629, 2620), (2661, 2620), (2670, 2620), (2677, 2671), (2678, 2678), (2680, 2678), (2691, 2678), (2699, 2692)]) (I : Into W t B p q' i) :
    headOf p = q ∧ tickets W t (i + 1) = tickets W t (i - (p - q)) ∧ (∀ v, 100000 ≤ v → W.ρ t i v = W.ρ t (i - (p - q)) v) ∧ Drawn W t B q (i - (p - q)) := by
  have := List.all_eq_true.1 quiet_ok _ h
  simp only [Bool.and_eq_true, Nat.beq_eq] at this
  obtain ⟨h1, h2⟩ := this
  subst h1
  exact ⟨rfl, I.back.none h2, I.back.keep, I.drawn⟩
theorem one_at {p q D x q' : Nat} {kd : Bool} (h : (p, q, D) ∈ [(1298, 1288, 1289), (1307, 1288, 1289), (1309, 1288, 1289), (1316, 1310, 1310), (2601, 2591, 2592), (2610, 2591, 2592), (2612, 2591, 2592), (2619, 2613, 2613)]) (hD : hears (home t) D = some (kd, x)) (I : Into W t B p q' i) :
    headOf p = q ∧ tickets W t (i + 1) = tickets W t (i - (p - q)) ++ [(kd, x, W.ρ t i (ans D 0) % 2 ^ 32)] ∧ (∀ v, 100000 ≤ v → W.ρ t i v = W.ρ t (i - (p - q)) v) ∧ Drawn W t B q (i - (p - q)) := by
  have h0 := List.all_eq_true.1 one_ok _ h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h0
  obtain ⟨h1, h2⟩ := h0
  subst h1
  exact ⟨rfl, I.back.one hD (by simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h; omega) (by simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h; omega) h2, I.back.keep, I.drawn⟩
/-- A branch behind the thread in its block was not taken. -/
theorem not_taken {p q q' r u : Nat} {c : Term} (I : Into W t B p q' i) (h1 : headOf p ≤ q) (h2 : q < p) (hl : line q = (some (r, true), .bra u)) (hc : look (bankAt q) r = some c) (ha : c.avoids (ans q 0) (ans p 8) = true) : c.eval (W.ρ t i) = 0 :=
  (W.way t).passed1 I.lt.le I.here (I.here ▸ (W.way t).pc_lt I.lt) h1 h2 hl hc ha

theorem to1264 {p : Nat} (TN : Lanes W N) (hB : sumTo N 32 = B) (I : Into W t B p 1264 i) (hp : p = 1263 ∨ p = 2699) : ∃ φ, Did B (home t) φ (tickets W t (i + 1)) ∧ W.ρ t (i + 1) 119712 = enc φ ∧ W.ρ t (i + 1) 119714 = enc φ := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := edge1264
  rcases hp with rfl | rfl
  · obtain ⟨-, e1, -, F⟩ := quiet_at (q := 1228) (by find) I
    have e2 := warm_is TN I.lt (I.past.mono (Nat.le_succ i)) I.here
    rw [hB] at e2
    refine ⟨some (warm B), ?_, ?_, ?_⟩
    · rw [e1, (F.other (by decide)).2 (by decide)]; exact .start
    · rw [edge_far W I.lt I.here I.next rfl a1 (by decide)]; exact e2
    · rw [edge_far W I.lt I.here I.next rfl a2 (by decide)]; exact e2
  · obtain ⟨-, e1, e2, F⟩ := quiet_at (q := 2692) (by find) I
    obtain ⟨φ, f1, f2⟩ := F.s2692 rfl
    refine ⟨φ, by rw [e1]; exact f1, ?_, ?_⟩
    · rw [edge_far W I.lt I.here I.next rfl a3 (by decide)]; exact (e2 _ (by decide)).trans f2
    · rw [edge_far W I.lt I.here I.next rfl a4 (by decide)]; exact (e2 _ (by decide)).trans f2

theorem less_num {ρ : Valuation} {φ : Option Nat} (h : ∀ n, φ = some n → n ≤ 11) (h1 : ρ 119712 = enc φ) : lessT.eval ρ ≠ 0 ↔ φ = some 0 ∨ φ = none := by
  have e : (enc φ + 1) % 2 ^ 32 < 2 ↔ φ = some 0 ∨ φ = none := by
    cases φ with
    | none => simp [enc]
    | some n => have := h n rfl; simp only [enc, Option.some.injEq, reduceCtorEq, or_false]; omega
  rw [← e]
  simp only [lessT, Term.eval, op_lt, op_add, h1, Nat.mod_mod]
  rw [show 2 % 2 ^ 32 = 2 from rfl]
  by_cases h2 : (enc φ + 1) % 2 ^ 32 < 2
  · rw [ite_eq_left h2]; exact ⟨fun _ => h2, fun _ => by decide⟩
  · rw [ite_eq_right h2]; exact ⟨fun h => absurd rfl h, fun h => absurd h h2⟩

theorem to1288 {p : Nat} (I : Into W t B p 1288 i) (hp : p = 1285 ∨ p = 1287) : ∃ n, Did B (home t) (some (n + 1)) (tickets W t (i + 1)) ∧ W.ρ t (i + 1) 119712 = n + 1 := by
  have h0 : tickets W t (i + 1) = tickets W t (i - (p - 1264)) ∧ (∀ v, 100000 ≤ v → W.ρ t i v = W.ρ t (i - (p - 1264)) v) ∧ Drawn W t B 1264 (i - (p - 1264)) ∧ lessT.eval (W.ρ t i) = 0 := by
    rcases hp with rfl | rfl
    all_goals
      obtain ⟨g, e1, e2, F⟩ := quiet_at (q := 1264) (by find) I
      exact ⟨e1, e2, F, not_taken I (q := 1276) (by rw [g]; decide) (by decide) brs_ok.1.1 brs_ok.1.2 (by decide)⟩
  obtain ⟨e1, e2, F, e3⟩ := h0
  obtain ⟨φ, f1, f2, -⟩ := F.s1264 rfl
  have h1 := (less_num (f1.low I.low) ((e2 _ (by decide)).trans f2)).not.1 (not_not.2 e3)
  have e4 : W.ρ t (i + 1) 119712 = W.ρ t i 119712 := by_contra fun h => absurd (I.next.symm.trans (head_change W I.lt (q := 1264) (by decide) (by decide +kernel) h)) (by decide)
  rw [e1, e4, e2 _ (by decide), f2]
  match φ, f1, h1 with
  | some (n + 1), f1, _ => exact ⟨n, f1, rfl⟩
  | some 0, _, h => exact absurd (.inl rfl) h
  | none, _, h => exact absurd (.inr rfl) h

/-- A number of a head stays where the thread comes to another. -/
theorem stays_at {p q r v : Nat} (I : Into W t B p q i) (hv : 100000 ≤ v) (ho : ((List.range len).all fun p => !ownBy p v || Nat.beq p r) = true) (h : q ≠ r) : W.ρ t (i + 1) v = W.ρ t i v :=
  by_contra fun h1 => h (I.next.symm.trans (head_change W I.lt hv ho h1))
theorem own1264 : ((List.range len).all fun p => !ownBy p 119712 || Nat.beq p 1264) = true := by decide +kernel
theorem own2580 : ((List.range len).all fun p => !ownBy p 137122 || Nat.beq p 2580) = true := by decide +kernel
theorem ge_num {ρ : Valuation} {B c S : Nat} (h : ρ 9804 = B) (hB : B ≤ 88) (hc : c ≤ 4) : (Term.binary (.setp .ge 32 false) (.var S) (.binary (.shl 32) (.var 9804) (.lit c))).eval ρ = if ρ S % 2 ^ 32 < B * 2 ^ c then 0 else 1 := by
  have e1 : B * 2 ^ c ≤ 1408 := (Nat.mul_le_mul hB (Nat.pow_le_pow_right (by decide) hc)).trans (by decide)
  simp only [Term.eval, op_ge, op_shl _ _ _ (show c ≤ 32 by omega) (show c < 2 ^ 32 by omega), h]
  rw [Nat.mod_eq_of_lt (show B * 2 ^ c < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show B * 2 ^ c < 2 ^ 32 by omega)]
  by_cases h1 : ρ S % 2 ^ 32 < B * 2 ^ c
  · rw [ite_eq_left h1, ite_eq_right (Nat.not_le_of_lt h1)]
  · rw [ite_eq_right h1, ite_eq_left (Nat.le_of_not_lt h1)]
theorem Into.sumB {p q : Nat} (I : Into W t B p q i) (h : within [(1214, 1367), (2580, 2700)] p = true) : W.ρ t i 9804 = B := I.sum h

theorem to1310 {p : Nat} (I : Into W t B p 1310 i) (hp : p = 1307 ∨ p = 1309) : ∃ n l a, Did B (home t) (some (n + 1)) l ∧ tickets W t (i + 1) = l ++ [(false, home t, a)] ∧ 8 * B ≤ a ∧ 148 ≤ 16 * B ∧ W.ρ t (i + 1) 119712 = n + 1 := by
  have h0 : tickets W t (i + 1) = tickets W t (i - (p - 1288)) ++ [(false, home t, W.ρ t i (ans 1289 0) % 2 ^ 32)] ∧ (∀ v, 100000 ≤ v → W.ρ t i v = W.ρ t (i - (p - 1288)) v) ∧ Drawn W t B 1288 (i - (p - 1288)) ∧ (goodT 1289 3 4).eval (W.ρ t i) = 0 := by
    rcases hp with rfl | rfl
    all_goals
      obtain ⟨g, e1, e2, F⟩ := one_at (q := 1288) (D := 1289) (by find) rfl I
      exact ⟨e1, e2, F, not_taken I (q := 1298) (by rw [g]; decide) (by decide) brs_ok.2.1.1 brs_ok.2.1.2 (by decide)⟩
  obtain ⟨e1, e2, F, e3⟩ := h0
  obtain ⟨n, f1, f2⟩ := F.s1288 rfl
  have h1 := (good_num (I.sum (by rcases hp with rfl | rfl <;> decide)) I.low (by decide) (by decide)).not.1 (not_not.2 e3)
  exact ⟨n, _, _, f1, e1, by omega, by omega, by rw [stays_at I (by decide) own1264 (by decide), e2 _ (by decide), f2]⟩

theorem to1317 {p : Nat} (I : Into W t B p 1317 i) (hp : p = 1298 ∨ p = 1316) : ∃ n, W.ρ t (i + 1) 119712 = n + 1 ∧ (W.ρ t (i + 1) 120482 = 0 ∧ Did B (home t) (some n) (tickets W t (i + 1)) ∨ W.ρ t (i + 1) 120482 = 1 ∧ Did B (home t) none (tickets W t (i + 1))) := by
  obtain ⟨-, a1, -, a2, -⟩ := edges1317
  rcases hp with rfl | rfl
  · obtain ⟨-, e1, e2, F⟩ := one_at (q := 1288) (D := 1289) (by find) rfl I
    obtain ⟨n, f1, f2⟩ := F.s1288 rfl
    have hs := I.sum (by decide)
    have h1 := (good_num hs I.low (by decide) (by decide)).1 ((took_br I.lt I.here brs_ok.2.1.1 brs_ok.2.1.2).1 (by rw [I.next]; decide))
    have h2 := (edge_far W I.lt I.here I.next rfl a1 (by decide)).trans (ge_num hs I.low (by decide))
    refine ⟨n, by rw [stays_at I (by decide) own1264 (by decide), e2 _ (by decide), f2], ?_⟩
    rw [h2, e1]
    change W.ρ t i 10412 % 2 ^ 32 < _ ∨ _ at h1
    change _ ∧ Did B _ _ (_ ++ [(false, home t, W.ρ t i 10412 % 2 ^ 32)]) ∨ _ ∧ Did B _ _ (_ ++ [(false, home t, W.ρ t i 10412 % 2 ^ 32)])
    split
    · exact .inl ⟨rfl, .first f1 (.home (by simp only [lim, Bool.false_eq_true, ite_false]; omega))⟩
    · exact .inr ⟨rfl, .out f1 (.none (by simp only [lim, Bool.false_eq_true, ite_false]; omega) (by simp only [lim, Bool.false_eq_true, ite_false]; omega))⟩
  · obtain ⟨-, e1, e2, F⟩ := one_at (q := 1310) (D := 1310) (by find) rfl I
    obtain ⟨n, l, a, f1, f2, f3, f4, f5⟩ := F.s1310 rfl
    have hs := I.sum (by decide)
    have h2 := (edge_far W I.lt I.here I.next rfl a2 (by decide)).trans (ge_num hs I.low (by decide))
    refine ⟨n, by rw [stays_at I (by decide) own1264 (by decide), e2 _ (by decide), f5], ?_⟩
    rw [h2, e1, f2, List.append_assoc]
    change _ ∧ Did B _ _ (l ++ [_, (false, 1 - home t, W.ρ t i 10580 % 2 ^ 32)]) ∨ _ ∧ Did B _ _ (l ++ [_, (false, 1 - home t, W.ρ t i 10580 % 2 ^ 32)])
    split
    · exact .inl ⟨rfl, .first f1 (.away (by simpa only [lim, Bool.false_eq_true, ite_false] using f3) (by simp only [lim, Bool.false_eq_true, ite_false]; omega) (by simp only [lim, Bool.false_eq_true, ite_false]; omega))⟩
    · exact .inr ⟨rfl, .out f1 (.both (by simpa only [lim, Bool.false_eq_true, ite_false] using f3) (by simp only [lim, Bool.false_eq_true, ite_false]; omega) (by simp only [lim, Bool.false_eq_true, ite_false]; omega))⟩

theorem to1360 {p : Nat} (I : Into W t B p 1360 i) (hp : p = 1350 ∨ p = 1359) : ∃ n, W.ρ t (i + 1) 119712 = n + 1 ∧ Did B (home t) (some n) (tickets W t (i + 1)) := by
  have h0 : tickets W t (i + 1) = tickets W t (i - (p - 1317)) ∧ (∀ v, 100000 ≤ v → W.ρ t i v = W.ρ t (i - (p - 1317)) v) ∧ Drawn W t B 1317 (i - (p - 1317)) ∧ W.ρ t i 120482 = 0 := by
    rcases hp with rfl | rfl
    all_goals
      obtain ⟨g, e1, e2, F⟩ := quiet_at (q := 1317) (by find) I
      exact ⟨e1, e2, F, not_taken I (q := 1318) (by rw [g]; decide) (by decide) brs_ok.2.2.1.1 brs_ok.2.2.1.2 (by decide)⟩
  obtain ⟨e1, e2, F, e3⟩ := h0
  obtain ⟨n, f1, f2⟩ := F.s1317 rfl
  rw [← e2 _ (by decide), e3] at f2
  rw [stays_at I (by decide) own1264 (by decide), e2 _ (by decide), e1]
  exact ⟨n, f1, (f2.resolve_right fun h => absurd h.1 (by decide)).2⟩

theorem to2580 {p : Nat} (I : Into W t B p 2580 i) (hp : p = 1276 ∨ p = 1318) : ∃ φ, (φ = some 0 ∨ φ = none) ∧ Did B (home t) φ (tickets W t (i + 1)) ∧ W.ρ t (i + 1) 137122 = enc φ := by
  rcases hp with rfl | rfl
  · obtain ⟨-, e1, e2, F⟩ := quiet_at (q := 1264) (by find) I
    obtain ⟨φ, f1, f2, f3⟩ := F.s1264 rfl
    have h1 := (took_br I.lt I.here brs_ok.1.1 brs_ok.1.2).1 (by rw [I.next]; decide)
    refine ⟨φ, (less_num (f1.low I.low) ((e2 _ (by decide)).trans f2)).1 h1, by rw [e1]; exact f1, ?_⟩
    rw [edge_far W I.lt I.here I.next rfl edge2580.1 (by decide)]; exact (e2 _ (by decide)).trans f3
  · obtain ⟨-, e1, e2, F⟩ := quiet_at (q := 1317) (by find) I
    obtain ⟨n, -, f2⟩ := F.s1317 rfl
    have h1 : W.ρ t i 120482 ≠ 0 := (took_br I.lt I.here brs_ok.2.2.1.1 brs_ok.2.2.1.2).1 (by rw [I.next]; decide)
    rw [e2 _ (by decide)] at h1
    exact ⟨none, .inr rfl, by rw [e1]; exact (f2.resolve_left fun h => h1 h.1).2, edge_far W I.lt I.here I.next rfl edge2580.2 (by decide)⟩

theorem to2591 {p : Nat} (I : Into W t B p 2591 i) (hp : p = 2588 ∨ p = 2590) : ∃ φ, (φ = some 0 ∨ φ = none) ∧ Did B (home t) φ (tickets W t (i + 1)) ∧ W.ρ t (i + 1) 137122 = enc φ := by
  rcases hp with rfl | rfl
  all_goals
    obtain ⟨-, e1, e2, F⟩ := quiet_at (q := 2580) (by find) I
    rw [stays_at I (by decide) own2580 (by decide), e2 _ (by decide), e1]
    exact F.s2580 (.inl rfl)

theorem to2613 {p : Nat} (I : Into W t B p 2613 i) (hp : p = 2610 ∨ p = 2612) : ∃ φ l a, (φ = some 0 ∨ φ = none) ∧ Did B (home t) φ l ∧ tickets W t (i + 1) = l ++ [(true, home t, a)] ∧ 4 * B ≤ a ∧ 148 ≤ 8 * B ∧ W.ρ t (i + 1) 137122 = enc φ := by
  have h0 : tickets W t (i + 1) = tickets W t (i - (p - 2591)) ++ [(true, home t, W.ρ t i (ans 2592 0) % 2 ^ 32)] ∧ (∀ v, 100000 ≤ v → W.ρ t i v = W.ρ t (i - (p - 2591)) v) ∧ Drawn W t B 2591 (i - (p - 2591)) ∧ (goodT 2592 2 3).eval (W.ρ t i) = 0 := by
    rcases hp with rfl | rfl
    all_goals
      obtain ⟨g, e1, e2, F⟩ := one_at (q := 2591) (D := 2592) (by find) rfl I
      exact ⟨e1, e2, F, not_taken I (q := 2601) (by rw [g]; decide) (by decide) brs_ok.2.2.2.1.1 brs_ok.2.2.2.1.2 (by decide)⟩
  obtain ⟨e1, e2, F, e3⟩ := h0
  obtain ⟨φ, f0, f1, f2⟩ := F.s2580 (.inr rfl)
  have h1 := (good_num (I.sum (by rcases hp with rfl | rfl <;> decide)) I.low (by decide) (by decide)).not.1 (not_not.2 e3)
  exact ⟨φ, _, _, f0, f1, e1, by omega, by omega, by rw [stays_at I (by decide) own2580 (by decide), e2 _ (by decide), f2]⟩

theorem quo_num {ρ : Valuation} {S : Nat} : (quoT S 2).eval ρ = ρ S % 2 ^ 32 / 4 := by
  simp only [quoT, Term.eval, op_shr _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide)]; rfl
theorem lt_num {ρ : Valuation} {B c S : Nat} (h : ρ 9804 = B) (hB : B ≤ 88) (hc : c ≤ 4) : (Term.binary (.setp .lt 32 false) (.var S) (.binary (.shl 32) (.var 9804) (.lit c))).eval ρ = if ρ S % 2 ^ 32 < B * 2 ^ c then 1 else 0 := by
  have e1 : B * 2 ^ c ≤ 1408 := (Nat.mul_le_mul hB (Nat.pow_le_pow_right (by decide) hc)).trans (by decide)
  simp only [Term.eval, op_lt, op_shl _ _ _ (show c ≤ 32 by omega) (show c < 2 ^ 32 by omega), h]
  rw [Nat.mod_eq_of_lt (show B * 2 ^ c < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show B * 2 ^ c < 2 ^ 32 by omega)]
theorem sel_num {ρ : Valuation} {x y z : Term} : (Term.ternary .selp x y z).eval ρ = if z.eval ρ = 0 then y.eval ρ else x.eval ρ := rfl

/-- What a second turn leaves: a ticket and its block, or none. -/
def Second (W : World k d C) (t : Thread k) (B i : Nat) : Prop := ∃ φ c, Did B (home t) (goOn φ) (tickets W t i) ∧ Rest B (home t) (tickets W t i) (some c) ∧ W.ρ t i 137890 = c / 4 ∧ W.ρ t i 137122 = enc φ ∧ (φ = some 0 ∨ φ = none)

theorem to2620 {p : Nat} (I : Into W t B p 2620 i) (hp : p = 2601 ∨ p = 2619) : W.ρ t (i + 1) 137888 = 1 ∧ Rest B (home t) (tickets W t (i + 1)) none ∨ W.ρ t (i + 1) 137888 = 0 ∧ Second W t B (i + 1) := by
  obtain ⟨-, a1, -, a2, -⟩ := edges2620
  obtain ⟨b1, b2⟩ := edges2620b
  rcases hp with rfl | rfl
  · obtain ⟨-, e1, e2, F⟩ := one_at (q := 2591) (D := 2592) (by find) rfl I
    obtain ⟨φ, f0, f1, f2⟩ := F.s2580 (.inr rfl)
    have hs := I.sum (by decide)
    have h1 := (good_num hs I.low (by decide) (by decide)).1 ((took_br I.lt I.here brs_ok.2.2.2.1.1 brs_ok.2.2.2.1.2).1 (by rw [I.next]; decide))
    have h2 := (edge_far W I.lt I.here I.next rfl a1 (by decide)).trans (ge_num hs I.low (by decide))
    have h3 := edge_far W I.lt I.here I.next rfl b1 (by decide)
    rw [sel_num, show (Term.binary (.setp .lt 32 false) (.var 20836) limT).eval (W.ρ t i) = _ from lt_num hs I.low (by decide), quo_num] at h3
    change W.ρ t i 20836 % 2 ^ 32 < _ ∨ _ at h1
    change _ = _ ++ [(true, home t, W.ρ t i 20836 % 2 ^ 32)] at e1
    unfold Second
    rw [h2, h3, e1, stays_at I (by decide) own2580 (by decide), e2 137122 (by decide), f2]
    split
    · have U : Turn B (home t) true [(true, home t, W.ρ t i 20836 % 2 ^ 32)] _ := .home (by simp only [lim, ite_true]; omega)
      exact .inr ⟨rfl, φ, _, f1.next f0 U, ⟨φ, _, _, f0, f1, U, rfl⟩, by rw [ite_eq_right (by decide)], rfl, f0⟩
    · exact .inl ⟨rfl, φ, _, _, f0, f1, .none (by simp only [lim, ite_true]; omega) (by simp only [lim, ite_true]; omega), rfl⟩
  · obtain ⟨-, e1, e2, F⟩ := one_at (q := 2613) (D := 2613) (by find) rfl I
    obtain ⟨φ, l, a, f0, f1, f2, f3, f4, f5⟩ := F.s2613 rfl
    have hs := I.sum (by decide)
    have h2 := (edge_far W I.lt I.here I.next rfl a2 (by decide)).trans (ge_num hs I.low (by decide))
    have h3 := edge_far W I.lt I.here I.next rfl b2 (by decide)
    rw [sel_num, show (Term.binary (.setp .ge 32 false) (.var 21004) limT).eval (W.ρ t i) = _ from ge_num hs I.low (by decide), quo_num] at h3
    change _ = _ ++ [(true, 1 - home t, W.ρ t i 21004 % 2 ^ 32)] at e1
    unfold Second
    rw [h2, h3, e1, f2, List.append_assoc, stays_at I (by decide) own2580 (by decide), e2 137122 (by decide), f5]
    split
    · have U : Turn B (home t) true [(true, home t, a), (true, 1 - home t, W.ρ t i 21004 % 2 ^ 32)] _ := .away (by simpa only [lim, ite_true] using f3) (by simp only [lim, ite_true]; omega) (by simp only [lim, ite_true]; omega)
      exact .inr ⟨rfl, φ, _, f1.next f0 U, ⟨φ, _, _, f0, f1, U, rfl⟩, by rw [ite_eq_left rfl], rfl, f0⟩
    · exact .inl ⟨rfl, φ, _, _, f0, f1, .both (by simpa only [lim, ite_true] using f3) (by simp only [lim, ite_true]; omega) (by simp only [lim, ite_true]; omega), rfl⟩

theorem to2671 {p : Nat} (I : Into W t B p 2671 i) (hp : p = 2661 ∨ p = 2670) : Second W t B (i + 1) := by
  have h0 : tickets W t (i + 1) = tickets W t (i - (p - 2620)) ∧ (∀ v, 100000 ≤ v → W.ρ t i v = W.ρ t (i - (p - 2620)) v) ∧ Drawn W t B 2620 (i - (p - 2620)) ∧ W.ρ t i 137888 = 0 := by
    rcases hp with rfl | rfl
    all_goals
      obtain ⟨g, e1, e2, F⟩ := quiet_at (q := 2620) (by find) I
      exact ⟨e1, e2, F, not_taken I (q := 2629) (by rw [g]; decide) (by decide) brs_ok.2.2.2.2.1.1 brs_ok.2.2.2.2.1.2 (by decide)⟩
  obtain ⟨e1, e2, F, e3⟩ := h0
  have f1 := F.s2620 rfl
  rw [← e2 _ (by decide), e3] at f1
  obtain ⟨φ, c, g1, g2, g3, g4, g5⟩ := (f1.resolve_left fun h => absurd h.1 (by decide)).2
  refine ⟨φ, c, ?_, ?_, ?_, ?_, g5⟩
  · rw [e1]; exact g1
  · rw [e1]; exact g2
  · rw [stays_at I (r := 2620) (by decide) (by decide +kernel) (by decide), e2 _ (by decide)]; exact g3
  · rw [stays_at I (by decide) own2580 (by decide), e2 _ (by decide)]; exact g4

theorem to2678 {p : Nat} (I : Into W t B p 2678 i) (hp : p = 1366 ∨ p = 2629 ∨ p = 2677) : W.ρ t (i + 1) 138405 = 1 ∧ Rest B (home t) (tickets W t (i + 1)) none ∨ W.ρ t (i + 1) 138405 = 0 ∧ ∃ φ, Did B (home t) φ (tickets W t (i + 1)) ∧ W.ρ t (i + 1) 138406 = enc φ := by
  rcases hp with rfl | rfl | rfl
  · obtain ⟨-, e1, e2, F⟩ := quiet_at (q := 1360) (by find) I
    obtain ⟨n, f1, f2⟩ := F.s1360 rfl
    have := f2.low I.low n rfl
    refine .inr ⟨edge_far W I.lt I.here I.next rfl edge2678a.2 (by decide), some n, by rw [e1]; exact f2, ?_⟩
    rw [edge_far W I.lt I.here I.next rfl edge2678a.1 (by decide)]
    simp only [Term.eval, op_add, e2 119712 (by decide), f1, enc]; omega
  · obtain ⟨-, e1, e2, F⟩ := quiet_at (q := 2620) (by find) I
    have h1 : W.ρ t i 137888 ≠ 0 := (took_br I.lt I.here brs_ok.2.2.2.2.1.1 brs_ok.2.2.2.2.1.2).1 (by rw [I.next]; decide)
    rw [e2 _ (by decide)] at h1
    exact .inl ⟨edge_far W I.lt I.here I.next rfl edge2678b.2 (by decide), by rw [e1]; exact ((F.s2620 rfl).resolve_right fun h => h1 h.1).2⟩
  · obtain ⟨-, e1, e2, F⟩ := quiet_at (q := 2671) (by find) I
    obtain ⟨φ, c, g1, -, -, g4, g5⟩ := F.s2671 rfl
    have hpi := I.past.mono (Nat.le_succ i)
    have h1 : W.ρ t (i + 1) 138405 = 0 := by
      rw [(W.way t).enters' I.lt I.here I.next rfl edge2678c.2, show (Term.var 21520).eval (bump 2677 (W.st t (i + 1)) (W.ρ t i)) = W.ρ t (i + 1) 21520 by rw [ans_is W I.lt (by decide) (by rw [I.here]; decide), I.here]; rfl,
        ans_is W I.lt (by decide) (by rw [I.here]; decide), I.here]
      change ((W.st t (i + 1)).regs 1042).getD 0 = 0
      rw [spin_regs I.lt hpi (W.clean hpi) I.here (1042, 0) (by simp)]; rfl
    refine .inr ⟨h1, goOn φ, by rw [e1]; exact g1, ?_⟩
    rw [edge_far W I.lt I.here I.next rfl edge2678c.1 (by decide), sel_num]
    simp only [Term.eval, op_eq, e2 137122 (by decide), g4]
    rcases g5 with rfl | rfl <;> decide

theorem to2692 {p : Nat} (I : Into W t B p 2692 i) (hp : p = 2680 ∨ p = 2691) : ∃ φ, Did B (home t) φ (tickets W t (i + 1)) ∧ W.ρ t (i + 1) 138406 = enc φ := by
  have h0 : tickets W t (i + 1) = tickets W t (i - (p - 2678)) ∧ (∀ v, 100000 ≤ v → W.ρ t i v = W.ρ t (i - (p - 2678)) v) ∧ Drawn W t B 2678 (i - (p - 2678)) ∧ W.ρ t i 138405 = 0 := by
    rcases hp with rfl | rfl
    all_goals
      obtain ⟨g, e1, e2, F⟩ := quiet_at (q := 2678) (by find) I
      exact ⟨e1, e2, F, not_taken I (q := 2678) (by rw [g]) (by decide) brs_ok.2.2.2.2.2.1 brs_ok.2.2.2.2.2.2 (by decide)⟩
  obtain ⟨e1, e2, F, e3⟩ := h0
  have f1 := F.s2678 rfl
  rw [← e2 _ (by decide), e3] at f1
  rw [e1, stays_at I (r := 2678) (by decide) (by decide +kernel) (by decide), e2 _ (by decide)]
  exact (f1.resolve_left fun h => absurd h.1 (by decide)).2

theorem toOther {p q : Nat} (I : Into W t B p q i) (hpr : p ∈ predR 14 q) (hq : (cutOf q).isSome) (hl : q < len) (ho : q ∉ told_) : (2700 ≤ q → Rest B (home t) (tickets W t (i + 1)) none) ∧ (q < 2700 → tickets W t (i + 1) = []) := by
  have h := List.all_eq_true.1 others_ok q (List.mem_range.2 hl)
  have hn : told_.any (Nat.beq q) = false := by
    rw [Bool.eq_false_iff]; intro h; obtain ⟨x, h1, h2⟩ := List.any_eq_true.1 h; rw [Nat.beq_eq] at h2; exact ho (h2 ▸ h1)
  rw [hn, Option.isNone_eq_false_iff.2 hq, Bool.false_or, Bool.false_or] at h
  have h := List.all_eq_true.1 h p hpr
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 := I.back.none h1
  rcases h2 with ⟨rfl, rfl⟩ | ⟨h2, h3⟩
  · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    have h4 : W.ρ t i 138405 ≠ 0 := (took_br I.lt I.here brs_ok.2.2.2.2.2.1 brs_ok.2.2.2.2.2.2).1 (by rw [I.next]; decide)
    obtain ⟨-, e1, e2, F⟩ := quiet_at (q := 2678) (by find) I
    rw [e2 _ (by decide)] at h4
    rw [e1]; exact ((F.s2678 rfl).resolve_right fun h => h4 h.1).2
  · have h5 := I.drawn.other fun h => by
      have := List.any_eq_false.1 h2 _ h; simp at this
    rw [e1]
    have h6 : 2700 ≤ headOf p ↔ 2700 ≤ q := by rw [← Nat.ble_eq, ← Nat.ble_eq, h3]
    exact ⟨fun h => h5.1 (h6.2 h), fun h => h5.2 (by omega)⟩

/-- **A scheduler's lane at the heads of its loop.** -/
theorem drawn_at (TN : Lanes W N) (h7 : wp t = 7) (h0 : rk t = 0) {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hc : (cutOf (W.pc t i)).isSome) : Drawn W t (sumTo N 32) (W.pc t i) i := by
  have hB := sum_blk TN.small
  have T := W.way t
  refine T.heads (fun q i => W.Past t i → Drawn W t (sumTo N 32) q i) (fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ⟨fun h => absurd h (by decide), fun _ => rfl⟩⟩) (fun {i p q} hi hpr hpc hq hc _ _ ih hp => ?_) hi hc hp
  any_goals exact fun h => absurd h (by decide)
  have hl : q < len := by
    rcases T.goes hi with h | ⟨h, -⟩
    · rw [hq] at h; rw [h] at hc; exact absurd hc (by decide +kernel)
    · rw [← hq]; exact ((T.nx hi).on.1.next h).2.1
  have hpi : W.Past t i := hp.mono (Nat.le_succ i)
  have I : Into W t (sumTo N 32) p q i := ⟨hi, hp, hpc, hq, hB, fun h => blocks_is TN hi hpi (by rw [show W.pc t i = p from hpc]; exact h), since_head hi hpc rfl, ih (hp.mono (by omega))⟩
  have hR : p ∈ predR 14 q := by
    have := came_role hi hp (by rw [show W.pc t (i + 1) = q from hq]; exact hl)
    rw [h7, h0, show W.pc t (i + 1) = q from hq, show W.pc t i = p from hpc] at this; exact this
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩ := preds_ok
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, toOther I hR hc hl⟩
  · rintro rfl; rw [p1] at hpr; exact to1264 TN rfl I (by simpa using hpr)
  · rintro rfl; rw [p2] at hpr; exact to1288 I (by simpa using hpr)
  · rintro rfl; rw [p3] at hpr; exact to1310 I (by simpa using hpr)
  · rintro rfl; rw [p4] at hpr; exact to1317 I (by simpa using hpr)
  · rintro rfl; rw [p5] at hpr; exact to1360 I (by simpa using hpr)
  · rintro (rfl | rfl)
    · rw [p6] at hpr; exact to2580 I (by simpa using hpr)
    · rw [p7] at hpr; exact to2591 I (by simpa using hpr)
  · rintro rfl; rw [p8] at hpr; exact to2613 I (by simpa using hpr)
  · rintro rfl; rw [p9] at hpr; exact to2620 I (by simpa using hpr)
  · rintro rfl; rw [p10] at hpr; exact to2671 I (by simpa using hpr)
  · rintro rfl; rw [p11] at hpr; exact to2678 I (by simpa using hpr)
  · rintro rfl; rw [p12] at hpr; exact to2692 I (by simpa using hpr)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.drawn_at
