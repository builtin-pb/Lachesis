import Kernels.MegaMoeEightGpus.Tap
import Kernels.MegaMoeEightGpus.IvT

/-! # How a thread gets from line to line: what the branches passed tell, what a head's numbers become -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- A branch passed was not taken, whatever its condition. -/
theorem Way.passed1 {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation} (T : Way e rs z st ρ) {i p q r u : Nat} {c : Term} (hi : i ≤ rs.length) (hp : (st i).pc = p) (hl : p < len) (h1 : headOf p ≤ q) (h2 : q < p) (hq : line q = (some (r, true), .bra u))
    (hc : look (bankAt q) r = some c) (ha : c.avoids (ans q 0) (ans p 8) = true) : c.eval (ρ i) = 0 := by
  obtain ⟨-, h3, h4, h5⟩ := T.at_ hi hp hl h1 h2
  have N := T.nx h4
  rw [T.still' hi hp hl h1 h2.le ha]
  obtain ⟨v, h6, h7, -⟩ := N.branch (by rw [h3]; exact hq)
  have h8 := N.on.2 (by rw [h3]; exact hc)
  rw [h6] at h8
  rw [← Option.some.inj h8]
  by_contra hv
  rw [h5, ite_eq_left hv] at h7
  have h9 := List.all_eq_true.1 targets _ (List.mem_range.2 (by omega : q < len))
  rw [hq] at h9
  simp only at h9
  rw [← h7] at h9
  exact absurd (no_head (p := p) (q := q + 1) (by omega) (by omega)) (by intro hn; rw [hn] at h9; cases h9)

/-- The last visit to a line that dominates a region: since then the thread is in the region. -/
theorem Way.since_dom {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation} (T : Way e rs z st ρ) {H : Nat} {l : List (Nat × Nat)} (ok : domOk H l = true) : ∀ {i}, i ≤ rs.length → within l (st i).pc = true → (st i).pc < tlen → ∃ j < i, (st j).pc = H ∧ ∀ m, j < m → m ≤ i → within l (st m).pc = true := by
  intro i
  induction i with
  | zero =>
    intro hi h hl
    have := T.dom ok hi h hl; simp [cnt] at this
  | succ i ih =>
    intro hi h hl
    obtain ⟨⟨a, b⟩, h1, h2⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
    have := List.all_eq_true.1 (List.all_eq_true.1 ok _ h1) ((st (i + 1)).pc - a) (List.mem_range.2 (by omega))
    rw [Bool.and_eq_true, show a + ((st (i + 1)).pc - a) = (st (i + 1)).pc by omega] at this
    have h0 : (st (i + 1)).pc ≠ 0 := by have := this.1; rw [blt_dec, decide_eq_true_eq] at this; omega
    have h3 := List.all_eq_true.1 this.2 _ (T.came (by omega) hl h0).2
    rw [Bool.or_eq_true, beq_dec, decide_eq_true_eq] at h3
    by_cases hH : (st i).pc = H
    · exact ⟨i, by omega, hH, fun m h4 h5 => by rw [show m = i + 1 by omega]; exact h⟩
    · obtain ⟨j, h4, h5, h6⟩ := ih (by omega) (h3.resolve_left hH) (T.lt_text (T.came (i := i) (by omega) hl h0).1 (by omega))
      refine ⟨j, by omega, h5, fun m h7 h8 => ?_⟩
      by_cases h9 : m = i + 1
      · rw [h9]; exact h
      · exact h6 m h7 (by omega)

variable {k : Job} {C : Calls} {W : World k C}

/-- The place of a number in a list of them. -/
macro "find" : tactic => `(tactic| repeat first | exact List.Mem.head _ | apply List.Mem.tail)

/-- What holds each time a thread comes to `q`. -/
theorem head_inv (W : World k C) {t : Thread k} {q : Nat} (h0 : q ≠ 0) (hq : q < tlen) (hc : (cutOf q).isSome) {R : Nat → Prop}
    (step : ∀ j, j < (W.runs t).length → W.pc t (j + 1) = q → W.pc t j ∈ predT q → (∀ m ≤ j, W.pc t m = q → R m) → R (j + 1)) : ∀ {i}, i ≤ (W.runs t).length → W.pc t i = q → R i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi hp
    cases i with
    | zero =>
      have h1 := (W.way t).pc0
      have h2 : (W.st t 0).pc = q := hp
      have hq : q < 6503 := hq
      have := (W.set.text t).cases; omega
    | succ j =>
      have hj : j < (W.runs t).length := hi
      refine step j hj hp ?_ fun m hm => ih m (by omega) (by omega)
      have h1 := ((W.way t).came hj (by change W.pc t (j + 1) < tlen; rw [hp]; exact hq) (by change W.pc t (j + 1) ≠ 0; rw [hp]; exact h0)).2
      change W.pc t j ∈ (match cutOf (W.pc t (j + 1)) with | some _ => predT (W.pc t (j + 1)) | none => [W.pc t (j + 1) - 1]) at h1
      rw [hp] at h1
      obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 hc
      rw [hB] at h1; exact h1

/-- A number that the line itself does not give. -/
theorem bump_far {p v : Nat} {s : State} {ρ : Valuation} (h : v < ans p 0 ∨ ans p 8 ≤ v) : bump p s ρ v = ρ v := by
  simp only [bump, show ¬(ans p 0 ≤ v ∧ v < ans p 8) by omega, ite_false]

/-- A branch that is taken had its condition; one passed had not. -/
theorem took_br {t : Thread k} {j p q r : Nat} {c : Term} (hj : j < (W.runs t).length) (hp : W.pc t j = p) (hl : line p = (some (r, true), .bra q)) (hc : look (bankAt p) r = some c) : (W.pc t (j + 1) ≠ p + 1 → c.eval (W.ρ t j) ≠ 0) ∧ (W.pc t (j + 1) ≠ q → c.eval (W.ρ t j) = 0) := by
  have N := (W.way t).nx hj
  obtain ⟨v, b1, b2, -⟩ := N.branch (show line (W.st t j).pc = _ from (congrArg line hp).trans hl)
  have b3 := N.on.2 (show look (bankAt (W.st t j).pc) r = some c from (congrArg (fun p => look (bankAt p) r) hp).trans hc)
  rw [b1] at b3; rw [← Option.some.inj b3]
  have b2 : W.pc t (j + 1) = if v ≠ 0 then q else p + 1 := by rw [← hp]; exact b2
  constructor
  · intro h h0; rw [ite_eq_right (by simp [h0])] at b2; exact h b2
  · intro h; by_contra h0; rw [ite_eq_left h0] at b2; exact h b2

theorem op_wide32 (x y : Nat) : AluOp.apply (.mulWide 32 false) [x, y] = (x % 2 ^ 32) * (y % 2 ^ 32) := op_wide 32 x y (by
  have h1 := Nat.mod_lt x (show 0 < 2 ^ 32 by decide); have h2 := Nat.mod_lt y (show 0 < 2 ^ 32 by decide)
  calc _ < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' h1 h2
    _ = _ := by decide)

/-- A line's answer keeps its value over another line. -/
theorem keep_ans (W : World k C) {t : Thread k} {j v : Nat} (hj : j < (W.runs t).length) (hv : v < 100000) (hn : v < ans (W.pc t j) 0 ∨ ans (W.pc t j) 8 ≤ v) : W.ρ t (j + 1) v = W.ρ t j v := by
  have T := W.way t
  refine T.keep hj (by change ¬(ans (W.pc t j) 0 ≤ v ∧ v < ans (W.pc t j) 8); omega) (Bool.eq_false_iff.2 fun h => ?_)
  rcases T.goes hj with h1 | ⟨h1, -⟩
  · rw [T.ownBy_end h1] at h; cases h
  · have := T.owned h ((T.nx hj).on.1.next h1).2.1; omega

theorem avoid_less {t : Term} {lo hi hi' : Nat} (ht : t.avoids lo hi' = true) (hl : hi ≤ hi') : t.avoids lo hi = true := by
  induction t with
  | lit => rfl
  | var v => simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq] at ht ⊢; omega
  | unary o x ih => exact ih ht
  | part x a b ih => exact ih ht
  | disp x a b ih => exact ih ht
  | binary o x y i1 i2 => simp only [Term.avoids, Bool.and_eq_true] at ht ⊢; exact ⟨i1 ht.1, i2 ht.2⟩
  | ternary o x y z i1 i2 i3 => simp only [Term.avoids, Bool.and_eq_true] at ht ⊢; exact ⟨⟨i1 ht.1.1, i2 ht.1.2⟩, i3 ht.2⟩

/-- A branch passed since the last head did not have its condition. -/
theorem passed_br {t : Thread k} {i p q r z : Nat} {c : Term} (hi : i ≤ (W.runs t).length) (hp : W.pc t i = p) (hl : p < len) (h1 : headOf p ≤ q) (h2 : q < p) (hq : line q = (some (r, true), .bra z)) (hc : look (bankAt q) r = some c) (ha : c.avoids (ans q 0) (ans p 8) = true) (hz : z ≠ q + 1) : c.eval (W.ρ t i) = 0 := by
  have T := W.way t
  obtain ⟨a1, a2, a3, a4⟩ := T.at_ hi hp hl h1 h2
  rw [T.still' hi hp hl h1 h2.le ha]
  exact (took_br a3 a2 hq hc).2 (by change (W.st t (i - (p - q) + 1)).pc ≠ z; rw [a4]; exact hz.symm)

theorem ite10 {p : Prop} {_ : Decidable p} (h : (if p then 1 else 0) ≠ 0) : p := by by_contra hp; exact h (ite_eq_right hp)

theorem ite01 {p : Prop} {_ : Decidable p} (h : (if p then 1 else 0) = 0) : ¬p := fun hp => by rw [ite_eq_left hp] at h; cases h
/-- What a number becomes on the way to a head, when the last line gave nothing that it rests on. -/
theorem edge_far (W : World k C) {t : Thread k} {j p q v : Nat} {l : List (Nat × Option Term)} {u : Term} (hj : j < (W.runs t).length) (hp : W.pc t j = p) (hq : W.pc t (j + 1) = q) (hl : edge p q = l) (h : (v, some u) ∈ l) (ha : u.avoids (ans p 0) (ans p 8) = true) : W.ρ t (j + 1) v = u.eval (W.ρ t j) := by
  rw [(W.way t).enters' hj hp hq hl h]
  exact eval_avoids (fun v hv => bump_far hv) u ha

/-- At a line, the thread has been at its block's head, and the numbers from before are as they were there. -/
theorem at_head (W : World k C) {t : Thread k} {i p q : Nat} (hi : i ≤ (W.runs t).length) (hp : W.pc t i = p) (hl : p < len) (h1 : headOf p = q) (h2 : q < p) : W.pc t (i - (p - q)) = q ∧ ∀ v, 100000 ≤ v ∨ v < ans q 0 → W.ρ t i v = W.ρ t (i - (p - q)) v := by
  have T := W.way t
  obtain ⟨-, m2, -, -⟩ := T.at_ (q := q) hi hp hl h1.le h2
  refine ⟨m2, fun v hv => T.still' (q := q) hi hp hl h1.le h2.le (t := .var v) ?_⟩
  simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans at *; unfold len at hl; omega

end Lachesis.MegaMoeEightGpus
