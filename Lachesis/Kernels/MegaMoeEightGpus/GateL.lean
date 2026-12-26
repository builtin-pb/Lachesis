import Kernels.MegaMoeEightGpus.GateR

/-!
# The experts' loop

Its turns go as `Did` has it: a number of first products (`warm` at the beginning, then one) before each second one, until the first ones have run out. At a gate (3089, 3092) a lane holds a second ticket (`Rest`); behind the loop it has found none. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-! ## The warm-up -/

def wavesF (S : Nat) : Nat := AluOp.apply (.shr 32 false) [AluOp.apply (.mulHi 32 false) [AluOp.apply (.shr 32 false) [AluOp.apply (.add 32) [AluOp.apply (.mulLo 32) [S, 24], 73], 1], 3714566311], 5]
def fewF (S : Nat) : Nat := AluOp.apply .selp [2, wavesF S, AluOp.apply (.setp .gt 32 false) [AluOp.apply (.add 32) [AluOp.apply (.mulLo 32) [S, 24], 73], 221]]
def moreF (S : Nat) : Nat := AluOp.apply (.max 32 false) [fewF S, AluOp.apply (.min 32 false) [AluOp.apply (.add 32) [wavesF S, 4294967295], 3]]
def warmF (S more : Nat) : Nat := AluOp.apply .selp [AluOp.apply .selp [more, fewF S, AluOp.apply (.setp .lt 32 false) [S, 641]], fewF S, AluOp.apply (.setp .lt 32 false) [AluOp.apply (.add 32) [AluOp.apply (.mulLo 32) [S, 24], 4294967221], 222]]
theorem warmF_is : ∀ S < 560, warmF S (moreF S) = warm S := by decide +kernel
def wavesT8 : Term := .binary (.shr 32 false) (.binary (.mulHi 32 false) (.binary (.shr 32 false) (.binary (.add 32) (.binary (.mulLo 32) sumT8 (.lit 24)) (.lit 73)) (.lit 1)) (.lit 3714566311)) (.lit 5)
def fewT8 : Term := .ternary .selp (.lit 2) wavesT8 (.binary (.setp .gt 32 false) (.binary (.add 32) (.binary (.mulLo 32) sumT8 (.lit 24)) (.lit 73)) (.lit 221))
def moreT8 : Term := .binary (.max 32 false) fewT8 (.binary (.min 32 false) (.binary (.add 32) wavesT8 (.lit 4294967295)) (.lit 3))
def warmT8 : Term := .ternary .selp (.ternary .selp (.var (ans 2772 0)) fewT8 (.binary (.setp .lt 32 false) sumT8 (.lit 641))) fewT8 (.binary (.setp .lt 32 false) (.binary (.add 32) (.binary (.mulLo 32) sumT8 (.lit 24)) (.lit 4294967221)) (.lit 222))
theorem warm_lines : (raw 2774 = some warmT8 ∧ raw 2772 = some moreT8) ∧ headOf 2783 = 2745 ∧ warmT8.avoids (ans 2774 0) (ans 2783 8) = true ∧ moreT8.avoids (ans 2772 0) (ans 2783 8) = true := by decide +kernel
theorem warm_num {ρ : Valuation} {B : Nat} (h : sumT8.eval ρ = B) (hB : B ≤ 559) (hm : ρ (ans 2772 0) = moreT8.eval ρ) : warmT8.eval ρ = warm B := by
  have e1 : moreT8.eval ρ = moreF (sumT8.eval ρ) := rfl
  have e2 : warmT8.eval ρ = warmF (sumT8.eval ρ) (ρ (ans 2772 0)) := rfl
  rw [e2, hm, e1, h]; exact warmF_is B (by omega)

/-- How the text writes the first products still to come: -1 when they have run out. -/
def enc : Option Nat → Nat | none => 4294967295 | some n => n
/-- What is to come after a second product. -/
def goOn : Option Nat → Option Nat | none => none | some _ => some 1
theorem warm_low {B : Nat} (h : B ≤ 559) : warm B ≤ 9 := by unfold warm; split <;> omega
theorem _root_.Lachesis.MegaMoeEightGpus.Arith.Did.low {B h : Nat} (hB : B ≤ 559) {φ : Option Nat} {l : List Draw} (D : Did B h φ l) : ∀ n, φ = some n → n ≤ 9 := by
  induction D with
  | start => intro n h; cases h; exact warm_low hB
  | first _ _ ih => intro n h; cases h; have := ih _ rfl; omega
  | second => intro n h; cases h; decide
  | _ => intro n h; cases h
theorem _root_.Lachesis.MegaMoeEightGpus.Arith.Did.next {B h : Nat} {φ : Option Nat} {l d : List Draw} {c : Nat} (D : Did B h φ l) (hφ : φ = some 0 ∨ φ = none) (T : Turn B h true d (some c)) : Did B h (goOn φ) (l ++ d) := by
  rcases hφ with rfl | rfl
  · exact .second D T
  · exact .seconds D T

def lessT : Term := .binary (.setp .lt 32 false) (.binary (.add 32) (.var 137121) (.lit 1)) (.lit 2)
theorem less_num {ρ : Valuation} {φ : Option Nat} (h : ∀ n, φ = some n → n ≤ 9) (h1 : ρ 137121 = enc φ) : lessT.eval ρ ≠ 0 ↔ φ = some 0 ∨ φ = none := by
  have e : (enc φ + 1) % 2 ^ 32 < 2 ↔ φ = some 0 ∨ φ = none := by
    cases φ with
    | none => simp [enc]
    | some n => have := h n rfl; simp only [enc, Option.some.injEq, reduceCtorEq, or_false]; omega
  rw [← e]
  simp only [lessT, Term.eval, op_lt, op_add, h1, Nat.mod_mod]
  rw [show 2 % 2 ^ 32 = 2 from rfl]
  exact ⟨ite10, fun h => by rw [ite_eq_left h]; decide⟩

theorem loop_preds : predT 2784 = [2783, 3117] ∧ predT 2942 = [2795, 2849] ∧ (cutOf 2784).isSome = true ∧ (cutOf 2942).isSome = true ∧ headOf 2795 = 2784 ∧ headOf 2804 = 2784 ∧ headOf 2849 = 2848 := by decide +kernel
theorem loop_brs : brOk 2795 2942 lessT = true ∧ brOk 2849 2942 (.var 138144) = true ∧ brOk 3004 3093 (.var 139936) = true ∧ brOk 3093 3118 (.var 140708) = true := by decide +kernel
theorem lap_edges : ((137121, some (Term.var (ans 2774 0))) ∈ edge 2783 2784 ∧ (137122, some (Term.unary .mov (.var (ans 2774 0)))) ∈ edge 2783 2784) ∧ ((137121, some (Term.unary .mov (.var 140704))) ∈ edge 3117 2784 ∧ (137122, some (Term.var 140704)) ∈ edge 3117 2784) ∧
    (138912, some (Term.var 137122)) ∈ edge 2795 2942 ∧ (138912, some (Term.lit 4294967295)) ∈ edge 2849 2942 := by refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> decide +kernel
theorem next_edges : (140704, some (Term.binary (.add 32) (.var 137121) (.lit 4294967295))) ∈ edge 2941 3093 ∧ (140704, some (Term.ternary .selp (.lit 4294967295) (.lit 1) (.binary (.setp .eq 32 false) (.var 138912) (.lit 4294967295)))) ∈ edge 3092 3093 := by refine ⟨?_, ?_⟩ <;> decide +kernel
theorem loop_own : headOfVar 137121 = some 2784 ∧ headOfVar 137122 = some 2784 ∧ headOfVar 138912 = some 2942 ∧ headOfVar 140704 = some 3093 := by decide +kernel
theorem dom2804 : domOk 2804 [(2805, 2849)] = true := by decide +kernel
theorem dom93 : domOk 3093 [(3094, 3118)] = true := by decide +kernel
theorem calm1 : ((List.range 24).all fun j => quiet 1 (2784 + j)) = true ∧ ((List.range 152).all fun j => quiet 1 (3093 + j)) = true ∧ ((List.range 40).all fun j => quiet 1 (2745 + j)) = true := by decide +kernel

namespace World
variable {t : Thread k} {B : Nat}
/-- **What a lane has heard when a turn of the experts' loop begins**, and what its numbers say. -/
def BeganE (W : World k C) (t : Thread k) (B i : Nat) : Prop := ∃ φ, Did B (home t) φ (W.tickets t 1 i) ∧ W.ρ t i 137121 = enc φ ∧ W.ρ t i 137122 = enc φ ∧ (goods B (W.tickets t 1 i)).length = cnt (W.st t) 3117 i
/-- And when it asks for a second product. -/
def SecondE (W : World k C) (t : Thread k) (B i : Nat) : Prop := ∃ φ, (φ = some 0 ∨ φ = none) ∧ Did B (home t) φ (W.tickets t 1 i) ∧ W.ρ t i 138912 = enc φ ∧ (goods B (W.tickets t 1 i)).length = cnt (W.st t) 3117 i
/-- The claims' numbers. -/
structure FitE (W : World k C) (t : Thread k) (B : Nat) : Prop where
  one : clB.Fit W t (Arith.lim B false) (2 * Arith.lim B false < 148)
  two : clC.Fit W t (Arith.lim B true) (2 * Arith.lim B true < 148)
  low : B ≤ 559
  sum : ∀ i ≤ (W.runs t).length, W.Past t i → within [(2758, 3245)] (W.pc t i) = true → sumT8.eval (W.ρ t i) = B
theorem fitE (S : Sums W) (t : Thread k) : FitE W t (expertBlks k C) := ⟨fitB S, fitC S, expert_few W.set, fun _ hi hp h => blocks_is S hi hp h⟩

/-- A claim that was made at 2784 went past the test there. -/
theorem past_test {i0 n : Nat} (hn : n ≤ (W.runs t).length) (hp : W.Past t n) (hI : clB.In W t i0 n) (hq : W.pc t n = 2848) : lessT.eval (W.ρ t i0) = 0 := by
  have T := W.way t
  obtain ⟨a1, a2, a3⟩ := hI
  have a2 : W.pc t i0 = 2784 := a2
  obtain ⟨j, j1, j2, j3⟩ := T.since_dom dom2804 hn (by rw [show (W.st t n).pc = 2848 from hq]; decide) (by rw [show (W.st t n).pc = 2848 from hq]; decide)
  have j2 : W.pc t j = 2804 := j2
  obtain ⟨g1, g2, g3, g4⟩ := to_head W (show j ≤ _ by omega) j2 (by decide)
  rw [loop_preds.2.2.2.2.2.1] at g1 g2 g3 g4
  have hj : i0 ≤ j := by
    by_contra h
    rcases Nat.lt_or_eq_of_le a1 with h1 | h1
    · have := j3 i0 (by omega) h1.le
      rw [show (W.st t i0).pc = 2784 from a2] at this; cases this
    · rw [h1, hq] at a2; cases a2
  have e : j - (2804 - 2784) = i0 := by
    by_contra hne
    by_cases h : j - (2804 - 2784) < i0
    · have := g3 i0 (by omega) hj; omega
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show j - (2804 - 2784) ≠ 0 by omega)
      rw [hm] at g2
      have hpr := came_from W (show m < _ by omega) g2 (by decide) (by decide) loop_preds.2.2.1
      rw [loop_preds.1] at hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      have h5 := a3 m (by omega) (by omega)
      have h6 : 2784 ≤ W.pc t m := h5.1
      have h7 : W.pc t m < 2848 := h5.2
      omega
  obtain ⟨r, l1, l2⟩ := brOk_is loop_brs.1
  have h1 := T.passed1 (i := j) (p := 2804) (q := 2795) (by omega) j2 (by decide) (by rw [loop_preds.2.2.2.2.2.1]; decide) (by decide) l1 l2 (by decide)
  rw [← h1]
  simp only [lessT, Term.eval]
  rw [g4 137121 (.inl (by decide)), e]

variable {i : Nat}
theorem cnt_in {i0 j : Nat} {t : Thread k} (h : i0 ≤ j) (h1 : ∀ m, i0 ≤ m → m < j → W.pc t m < 3117) : cnt (W.st t) 3117 j = cnt (W.st t) 3117 i0 :=
  Look.cnt_same h fun m a b => by have := h1 m a b; change W.pc t m ≠ _; omega

/-- **At 2942**, if the turns' beginnings before are as they should be. -/
theorem at42 (F : FitE W t B) (H : ∀ i0 < i, W.Past t i0 → W.pc t i0 = 2784 → BeganE W t B i0) (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 2942) : SecondE W t B i := by
  have T := W.way t
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_first W (t := t) (i := i) (by rw [hpc]; decide))
  have hj : j < (W.runs t).length := hi
  have hpr := came_from W hj hpc (by decide) (by decide) loop_preds.2.2.2.1
  rw [loop_preds.2.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h | h
  · obtain ⟨g1, g2, g3, g4⟩ := to_head W hj.le h (by decide)
    rw [loop_preds.2.2.2.2.1] at g1 g2 g3 g4
    obtain ⟨φ, b1, b2, b3, b4⟩ := H _ (show j - (2795 - 2784) < j + 1 by omega) (hp.mono (by omega)) g2
    obtain ⟨r, l1, l2⟩ := brOk_is loop_brs.1
    have h1 := (took_br hj h l1 l2).1 (by rw [hpc]; decide)
    have h2 := (less_num (b1.low F.low) ((g4 137121 (.inl (by decide))).trans b2)).1 h1
    refine ⟨φ, h2, ?_, ?_, ?_⟩
    · rw [tickets_same (show j - (2795 - 2784) ≤ j + 1 by omega) fun y a b => by rw [g3 y a (by omega)]; exact quiet_in calm1.1 (by omega) (by omega)]; exact b1
    · rw [edge_far W hj h hpc rfl lap_edges.2.2.1 (by decide)]; exact (g4 137122 (.inl (by decide))).trans b3
    · rw [tickets_same (show j - (2795 - 2784) ≤ j + 1 by omega) fun y a b => by rw [g3 y a (by omega)]; exact quiet_in calm1.1 (by omega) (by omega), b4]
      exact (cnt_in (by omega) fun m a b => by rw [g3 m a (by omega)]; omega).symm
  · obtain ⟨g1, g2, g3, g4⟩ := to_head W hj.le h (by decide)
    rw [loop_preds.2.2.2.2.2.2] at g1 g2 g3 g4
    obtain ⟨r, l1, l2⟩ := brOk_is loop_brs.2.1
    have h3 : W.ρ t j 138144 ≠ 0 := (took_br hj h l1 l2).1 (by rw [hpc]; decide)
    rw [g4 138144 (.inl (by decide))] at h3
    obtain ⟨i0, h1 | h1⟩ := F.one.ends (show j - (2849 - 2848) ≤ _ by omega) (hp.mono (by omega)) g2
    · obtain ⟨x, a, h1⟩ := h1; exact absurd h1.flag h3
    obtain ⟨d, h6, h7⟩ := h1.asks
    obtain ⟨f1, f2, f3⟩ := h1.from_
    obtain ⟨φ, b1, b2, b3, b4⟩ := H i0 (by omega) (hp.mono (by omega)) f2
    have h8 := past_test (show j - (2849 - 2848) ≤ _ by omega) (hp.mono (by omega)) h1.from_ g2
    have h9 := (less_num (b1.low F.low) b2).not.1 (not_not.2 h8)
    obtain ⟨m, rfl⟩ : ∃ m, φ = some (m + 1) := by
      match φ, h9 with
      | none, h => exact absurd (.inr rfl) h
      | some 0, h => exact absurd (.inl rfl) h
      | some (m + 1), _ => exact ⟨m, rfl⟩
    have e1 : W.tickets t 1 (j + 1) = W.tickets t 1 i0 ++ d := by
      rw [tickets_same (show j - (2849 - 2848) ≤ j + 1 by omega) fun y a b => by rw [g3 y a (by omega)]; exact quiet_in still_behind.1 (by omega) (by omega)]; exact h6
    refine ⟨none, .inr rfl, ?_, edge_far W hj h hpc rfl lap_edges.2.2.2 rfl, ?_⟩
    · rw [e1]; exact .out b1 h7.turn
    · rw [e1, goods_append, List.length_append, b4, h7.good]
      refine (cnt_in (show i0 ≤ j + 1 by omega) fun y a b => ?_).symm
      by_cases hy : y < j - (2849 - 2848)
      · have : W.pc t y < 2848 := (f3 y a hy).2; omega
      · rw [g3 y (by omega) (by omega)]; omega

/-- **Behind a second claim that held** (3005 to 3092, the gates among them) a lane rests with its ticket. -/
theorem holding (F : FitE W t B) (H : ∀ i0 < i, W.Past t i0 → W.pc t i0 = 2784 → BeganE W t B i0) (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hin : within [(3005, 3093)] (W.pc t i) = true) :
    ∃ φ x a l, (φ = some 0 ∨ φ = none) ∧ Rest B (home t) (W.tickets t 1 i) (some a) ∧ Did B (home t) (goOn φ) (W.tickets t 1 i) ∧ W.ρ t i 138912 = enc φ ∧ goods B (W.tickets t 1 i) = l ++ [(true, x, a)] ∧ l.length = cnt (W.st t) 3117 i ∧ x < 2 ∧ a < 14 * B ∧ W.ρ t i 139938 = a / 14 ∧ W.ρ t i 139937 = sliceOf true x a := by
  have hin' : 3005 ≤ W.pc t i ∧ W.pc t i < 3093 := by simpa only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] using hin
  obtain ⟨i0, n, x, a, h1, h2, h3, h4, h5⟩ := F.two.behind onC hi hp (by unfold tlen; omega) hin
  obtain ⟨d, h6, h7⟩ := h2.asks
  obtain ⟨f1, f2, f3⟩ := h2.from_
  have h3' : ∀ y, n ≤ y → y ≤ i → 2995 ≤ W.pc t y ∧ W.pc t y < 3093 := fun y a b => by
    have := h3 y a b
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this
    change 2995 ≤ _ ∧ _ ≤ 3004 ∨ _ at this; omega
  have hr : ∀ y, i0 ≤ y → y ≤ i → 2942 ≤ W.pc t y ∧ W.pc t y < 3093 := fun y a b => by
    by_cases hy : y < n
    · have h1 : 2942 ≤ W.pc t y := (f3 y a hy).1
      have h2 : W.pc t y < 2995 := (f3 y a hy).2
      omega
    · have := h3' y (by omega) b; omega
  obtain ⟨φ, b0, b1, b2, b3⟩ := at42 F (fun j hj => H j (by omega)) (show i0 ≤ _ by omega) (hp.mono (by omega)) f2
  have e1 : W.tickets t 1 i = W.tickets t 1 i0 ++ d := by
    rw [tickets_same h1.le fun y a b => quiet_in still_behind.2.1 (h3' y a b.le).1 (by have := (h3' y a b.le).2; omega)]; exact h6
  have h8 : Turn B (home t) true d (some a) := h7.turn
  refine ⟨φ, x, a, goods B (W.tickets t 1 i0), b0, ⟨φ, _, d, b0, b1, h8, e1⟩, by rw [e1]; exact b1.next b0 h8, ?_, by rw [e1, goods_append, h7.good]; rfl, ?_, h2.low.1, h2.low.2, h4, h5⟩
  · rw [← b2]
    refine (W.way t).same loop_own.2.2.1 (by decide) (show i0 ≤ i by omega) hi fun m m1 m2 m3 => ?_
    have m3 : W.pc t m = 2942 := m3
    -- the head is not come to again
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    have hpr := came_from W (show m' < _ by omega) m3 (by decide) (by decide) loop_preds.2.2.2.1
    rw [loop_preds.2.1] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    have := hr m' (by omega) (by omega); omega
  · rw [b3]
    exact (cnt_in (show i0 ≤ i by omega) fun y a b => by have := hr y a b.le; omega).symm
end World
end Lachesis.MegaMoeEightGpus
