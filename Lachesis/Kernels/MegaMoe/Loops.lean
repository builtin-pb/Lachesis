import Kernels.MegaMoe.SValid
import Kernels.MegaMoe.Say

/-! # Three loops' addresses, by what their counters are -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- The place of a number in a list of them. -/
macro "find" : tactic => `(tactic| repeat first | exact List.Mem.head _ | apply List.Mem.tail)

/-- What holds each time a thread comes to `q`. -/
theorem head_inv (W : World k d C) {t : Thread k} {q : Nat} (h0 : q ≠ 0) (hq : q < len) (hc : (cutOf q).isSome) {R : Nat → Prop}
    (step : ∀ j, j < (W.runs t).length → W.pc t (j + 1) = q → W.pc t j ∈ predT q → (∀ m ≤ j, W.pc t m = q → R m) → R (j + 1)) : ∀ {i}, i ≤ (W.runs t).length → W.pc t i = q → R i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi hp
    cases i with
    | zero => exact absurd ((W.way t).pc0.symm.trans hp).symm h0
    | succ j =>
      have hj : j < (W.runs t).length := hi
      refine step j hj hp ?_ fun m hm => ih m (by omega) (by omega)
      have h1 := ((W.way t).came hj (by change W.pc t (j + 1) < len; rw [hp]; exact hq)).2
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

/-- The lanes that clear the table's words, 128 apart. -/
theorem loop608 {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 608) : W.ρ t i 108961 ≤ 1079 ∧ W.ρ t i 108960 = bufA k + 21009152 + 4 * W.ρ t i 108961 := by
  have T := W.way t
  have hB := (buf_room W).2.1
  refine head_inv W (R := fun i => W.Past t i → W.ρ t i 108961 ≤ 1079 ∧ W.ρ t i 108960 = bufA k + 21009152 + 4 * W.ρ t i 108961) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr ih hp => ?_) hi hpc hp
  have hpr : W.pc t j = 607 ∨ W.pc t j = 613 := by
    have h : predT 608 = [607, 613] := by decide +kernel
    rw [h] at hpr; simpa using hpr
  have hpj := hp.mono (Nat.le_succ j)
  rcases hpr with h | h
  · have e1 := T.enters' hj h hq (edge_eq% 607 608) (.head _)
    have e2 := T.enters' hj h hq (edge_eq% 607 608) (.tail _ (.head _))
    have h1 := (fit hj.le hpj (by rw [h]; decide)).1.base 1 rfl
    have h1 : W.ρ t j 1 < 512 := by rw [h1]; change 32 * wp t + ln t < 512; have := W.wp_lt t; have := ln_lt t; omega
    have hb := buf hj.le hpj (by rw [h]; decide) (by rw [h]; decide)
    simp only [Term.eval, op_mov, op_add, op_wide32, bump_far (p := 607) (v := 1) (.inl (by decide)), bump_far (p := 607) (v := 1036) (.inl (by decide)), hb] at e1 e2
    rw [e2]; exact ⟨by omega, by rw [e1]; omega⟩
  · have e1 := T.enters' hj h hq (edge_eq% 613 608) (.head _)
    have e2 := T.enters' hj h hq (edge_eq% 613 608) (.tail _ (.head _))
    obtain ⟨m1, m2, -, -⟩ := T.at_ (q := 608) hj.le h (by decide) (by decide +kernel) (by decide)
    have s1 := T.still' (q := 608) hj.le h (by decide) (by decide +kernel) (by decide) (t := .var 108960) (by decide)
    have s2 := T.still' (q := 608) hj.le h (by decide) (by decide +kernel) (by decide) (t := .var 108961) (by decide)
    obtain ⟨r1, r2⟩ := ih (j - 5) (Nat.sub_le ..) m2 (hpj.mono (Nat.sub_le ..))
    have hc := (took_br hj h (r := 456) (q := 608) (c := .binary (.setp .lt 32 false) (.var 108961) (.lit 952)) (by decide +kernel) (by decide +kernel)).1 (by rw [hq]; decide)
    simp only [Term.eval, op_lt] at s1 s2 hc
    rw [ne_eq, ite_eq_right_iff, Classical.not_imp] at hc
    simp only [Term.eval, op_mov, op_add, bump_far (p := 613) (v := 108960) (.inr (by decide)), bump_far (p := 613) (v := 108961) (.inr (by decide))] at e1 e2
    have hc := hc.1
    rw [show (613 : Nat) - 608 = 5 from rfl] at s1 s2
    rw [s1, r2] at e1; rw [s2] at e2 hc
    constructor <;> omega
/-- A line's answer keeps its value over another line. -/
theorem keep_ans (W : World k d C) {t : Thread k} {j v : Nat} (hj : j < (W.runs t).length) (hv : v < 100000) (hn : v < ans (W.pc t j) 0 ∨ ans (W.pc t j) 8 ≤ v) : W.ρ t (j + 1) v = W.ρ t j v := by
  have T := W.way t
  refine T.keep hj (by change ¬(ans (W.pc t j) 0 ≤ v ∧ v < ans (W.pc t j) 8); omega) (Bool.eq_false_iff.2 fun h => ?_)
  rcases T.goes hj with h1 | ⟨h1, -⟩
  · unfold ownBy at h; rw [h1, show cutOf len = none by decide +kernel] at h; cases h
  · have := T.owned h ((T.nx hj).on.1.next h1).2.1; omega

/-- The clearing of four blocks' words at once: how its numbers belong together. -/
theorem loop911 {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hpc : W.pc t i = 911) :
    (W.ρ t i 114338 + 128) % 2 ^ 32 = (W.ρ t i 7012 + W.ρ t i 114336) % 2 ^ 32 ∧ W.ρ t i 114339 % 2 ^ 32 = (W.ρ t i 7012 + W.ρ t i 114336) % 2 ^ 32 ∧ W.ρ t i 114340 % 2 ^ 32 = (W.ρ t i 7012 + W.ρ t i 114336 + 128) % 2 ^ 32 := by
  have T := W.way t
  refine head_inv W (R := fun i => (W.ρ t i 114338 + 128) % 2 ^ 32 = (W.ρ t i 7012 + W.ρ t i 114336) % 2 ^ 32 ∧ W.ρ t i 114339 % 2 ^ 32 = (W.ρ t i 7012 + W.ρ t i 114336) % 2 ^ 32 ∧ W.ρ t i 114340 % 2 ^ 32 = (W.ρ t i 7012 + W.ρ t i 114336 + 128) % 2 ^ 32) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr ih => ?_) hi hpc
  have hpr : W.pc t j = 910 ∨ W.pc t j = 965 := by
    have h : predT 911 = [910, 965] := by decide +kernel
    rw [h] at hpr; simpa using hpr
  rcases hpr with h | h
  · have k1 := keep_ans W hj (v := 7012) (by decide) (by rw [h]; decide)
    have e0 := T.enters' hj h hq (edge_eq% 910 911) (v := 114336) (by find)
    have e1 := T.enters' hj h hq (edge_eq% 910 911) (v := 114338) (by find)
    have e2 := T.enters' hj h hq (edge_eq% 910 911) (v := 114339) (by find)
    have e3 := T.enters' hj h hq (edge_eq% 910 911) (v := 114340) (by find)
    simp only [Term.eval, op_mov, op_add, bump_far (p := 910) (v := 7012) (.inl (by decide)), bump_far (p := 910) (v := 1) (.inl (by decide))] at e0 e1 e2 e3
    rw [e0, e1, e2, e3, k1]; omega
  · have k1 := keep_ans W hj (v := 7012) (by decide) (by rw [h]; decide)
    have e0 := T.enters' hj h hq (edge_eq% 965 911) (v := 114336) (by find)
    have e1 := T.enters' hj h hq (edge_eq% 965 911) (v := 114338) (by find)
    have e2 := T.enters' hj h hq (edge_eq% 965 911) (v := 114339) (by find)
    have e3 := T.enters' hj h hq (edge_eq% 965 911) (v := 114340) (by find)
    obtain ⟨m1, m2, -, -⟩ := T.at_ (q := 911) hj.le h (by decide) (by decide +kernel) (by decide)
    have st : ∀ v, 100000 ≤ v ∨ v < 7388 → W.ρ t j v = W.ρ t (j - (965 - 911)) v := fun v hv => T.still' (q := 911) hj.le h (by decide) (by decide +kernel) (by decide) (t := .var v) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
    have r := ih (j - (965 - 911)) (Nat.sub_le ..) m2
    rw [← st 114336 (by decide), ← st 114338 (by decide), ← st 114339 (by decide), ← st 114340 (by decide), ← st 7012 (by decide)] at r
    simp only [Term.eval, op_mov, op_add, bump_far (p := 965) (v := 114336) (.inr (by decide)), bump_far (p := 965) (v := 114338) (.inr (by decide)), bump_far (p := 965) (v := 114339) (.inr (by decide)), bump_far (p := 965) (v := 114340) (.inr (by decide))] at e0 e1 e2 e3
    rw [e0, e1, e2, e3, k1]; omega
/-- An address of the third clearing: word `x % 88` of a table, `x` being told apart from the counter by `z`. -/
def idxT (v c : Nat) : Term := .binary (.add 32) (.ternary (.madLo 32) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.var v) (.lit 3123612579)) (.lit 6)) (.lit 4294967208) (.binary (.add 32) (.binary (.add 32) (.var 7012) (.lit c)) (.var 114336))) (.lit 4294967040)
def adrT (v c o : Nat) (two : Bool) : Term :=
  let w := Term.binary (.mulWide 32 false) (idxT v c) (.lit 4)
  let a := Term.binary (.add 64) (.var 1036) w
  .disp (bif two then .binary (.add 64) a w else a) 64 (o : Int)
def clears : List (Nat × Nat × Nat × Nat × Bool) := [(933, 114338, 128, 37632, false), (934, 114338, 128, 4231936, false), (936, 114338, 128, 8426240, true), (937, 114338, 128, 16814848, false),
  (943, 114339, 256, 37632, false), (944, 114339, 256, 4231936, false), (946, 114339, 256, 8426240, true), (947, 114339, 256, 16814848, false),
  (953, 114340, 384, 37632, false), (954, 114340, 384, 4231936, false), (956, 114340, 384, 8426240, true), (957, 114340, 384, 16814848, false)]
theorem clears_ok : (clears.all fun (p, v, c, o, two) => Nat.beq (headOf p) 911 && (gtaps (line p).2).all fun x => Nat.beq x.2 (bif two then 8 else 4) && (rd (bankAt p) x.1).any fun t => sameT (strip t) (adrT v c o two)) = true := by decide +kernel

theorem idx_ok {ρ : Valuation} {v c : Nat} (h : (ρ v + 256) % 2 ^ 32 = (ρ 7012 + c + ρ 114336) % 2 ^ 32) : (idxT v c).eval ρ = ρ v % 2 ^ 32 % 88 := by
  have hx : ρ v % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have e1 := magic (M := 3123612579) (s := 38) (d := 88) (a := ρ v % 2 ^ 32) (by decide) (by decide) (by decide) (by decide) hx
  have e2 : (ρ v % 2 ^ 32 * (3123612579 % 2 ^ 32) / 2 ^ 32) % 2 ^ 32 / 2 ^ 6 = ρ v % 2 ^ 32 / 88 := by
    rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' hx (by decide))), Nat.div_div_eq_div_mul]; exact e1
  simp only [idxT, Term.eval, op_mad, op_add, op_hi, op_shr _ _ _ (show 6 ≤ 32 by decide) (show 6 < 2 ^ 32 by decide)]
  rw [e2]; omega

/-- `n` bytes at `v` on their size, before the end of the table of rows. -/
def InLow (k : KLaunch) (v n : Nat) : Prop := bufA k ≤ v ∧ v + n ≤ bufA k + 22246144 ∧ v % n = 0 ∧ 0 < n
theorem InLow.buf {k : KLaunch} {v n : Nat} (h : InLow k v n) : InBuf k v n := ⟨h.1, h.2.1.trans (Nat.add_le_add_left (by decide) _), h.2.2⟩

/-- **The four blocks' words that are cleared lie before the table's end.** -/
theorem clears_in {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {v c o : Nat} {two : Bool} (hc : (W.pc t i, v, c, o, two) ∈ clears) {x : Src Nat × Nat} (hx : x ∈ gtaps (line (W.pc t i)).2) : ∃ a, (W.st t i).val (env k d t) x.1 = some a ∧ InLow k a x.2 := by
  have T := W.way t
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h := List.all_eq_true.1 clears_ok _ hc
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨hh, h⟩ := h
  have h := List.all_eq_true.1 h x hx
  rw [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨hn, h⟩ := h
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  have key : ∀ q ∈ clears, 911 < q.1 ∧ q.1 < 965 ∧ (q.2.1 = 114338 ∧ q.2.2.1 = 128 ∨ q.2.1 = 114339 ∧ q.2.2.1 = 256 ∨ q.2.1 = 114340 ∧ q.2.2.1 = 384) ∧ q.2.2.2.1 ≤ 16814848 ∧ q.2.2.2.1 % 8 = 0 := by decide
  obtain ⟨p1, p2, hv, ho, ho8⟩ := key _ hc
  simp only at p1 p2 hv ho ho8
  obtain ⟨-, m2, -, -⟩ := T.at_ (q := 911) hi.le rfl (T.pc_lt hi) (by change headOf (W.pc t i) ≤ 911; omega) p1
  have r := loop911 (i := i - (W.pc t i - 911)) (by omega) m2
  have st : ∀ v, 100000 ≤ v ∨ v < 7388 → W.ρ t i v = W.ρ t (i - (W.pc t i - 911)) v := fun v hv => T.still' (q := 911) hi.le rfl (T.pc_lt hi) (by change headOf (W.pc t i) ≤ 911; omega) p1.le (t := .var v) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; change _ < ans 911 0 ∨ ans (W.pc t i) 8 ≤ v; unfold ans; omega)
  rw [← st 114336 (by decide), ← st 114338 (by decide), ← st 114339 (by decide), ← st 114340 (by decide), ← st 7012 (by decide)] at r
  have hr : (W.ρ t i v + 256) % 2 ^ 32 = (W.ρ t i 7012 + c + W.ρ t i 114336) % 2 ^ 32 := by
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hb := buf hi.le hp (by omega) N.lt
  obtain ⟨hB, h64, h16⟩ := buf_room W
  refine ⟨_, rd_ok N.win N.lt32 N.on.2 h1, ?_⟩
  have h88 := Nat.mod_lt (W.ρ t i v % 2 ^ 32) (show 0 < 88 by decide)
  rw [← strip_eval, sameT_eq h2, adrT, disp_eval, hn]
  cases two with
  | true =>
    simp only [Bool.cond_true, Term.eval, op_add, op_wide32, hb]
    rw [show (idxT v c).eval (W.ρ t i) = _ from idx_ok hr]
    refine ⟨?_, ?_, ?_, by decide⟩ <;> omega
  | false =>
    simp only [Bool.cond_false, Term.eval, op_add, op_wide32, hb]
    rw [show (idxT v c).eval (W.ρ t i) = _ from idx_ok hr]
    refine ⟨?_, ?_, ?_, by decide⟩ <;> omega
end Lachesis.MegaMoe
