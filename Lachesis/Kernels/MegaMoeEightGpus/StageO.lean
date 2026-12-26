import Kernels.MegaMoeEightGpus.StageF
import Kernels.MegaMoeEightGpus.Commit
import Kernels.MegaMoeEightGpus.Tasks
import Kernels.MegaMoeEightGpus.TotalDef
import Kernels.MegaMoeEightGpus.Waits
import Kernels.MegaMoeEightGpus.Spec

/-!
# What the lines at a stage's words record

At which word a line is, by the number of the step; and the record of a loader's or the relay's arrival, of a wait, and of the matrix unit's signals. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The word at place `b` for the stage of the `n`-th step after the last, in the block's own window, or in the first block's (`lead`). -/
def wordT (lead : Bool) (b n : Nat) (F : Term) : Term := addT (addT (bif lead then .lit 0 else .var 4) (.lit (1024 + b))) (mulT (remT (addT F (.lit n)) 6) 8)
/-- The phase that a wait for a full stage asks for, and one for an empty one. -/
def phaseT (full : Bool) (F : Term) : Term := bif full then divT F 6 else remT (addT (divT F 6) (.lit 1)) 2

/-- The operand that is a barrier word's address. -/
def wordOf : Instr Nat → Option (Src Nat)
  | .arrive _ _ _ a _ _ | .commit a _ | .cpBulk _ _ _ _ _ (some a) _ _ | .waitLoop _ _ _ a _ _ _ _ _ _ => some a
  | _ => none
def askOf : Instr Nat → Option (Src Nat)
  | .waitLoop _ _ _ _ .parity q _ _ _ _ => some q
  | _ => none

/-- A term's value tried for the small numbers that it rests on, in the block of rank `r`; as `tryAt`, for terms that do not name the thread otherwise. -/
def tryR (p r : Nat) (t : Term) (P : Nat → Bool) : Bool :=
  let ks := maps p t
  let e := expand ks p 40 t
  let ps := asked ks p
  match bounds smallOf (ps.foldr (fun x a => varsOf x.1 (varsOf x.2 a)) (varsOf e [])) with
  | some vs => let us := 4 :: vs.map (·.1)
    vs.all (fun x => !Nat.beq x.1 4) && usesOnly us e && ps.all (fun x => usesOnly us x.1 && usesOnly us x.2) && allOver (fun σ => ps.all (fun x => Nat.blt (x.1.eval σ) (2 ^ 25) && Nat.blt (x.2.eval σ) 2) && P (e.eval σ)) vs (fun _ => r * 2 ^ 24)
  | none => false

/-- Term `T` of line `p` has the value of `E`. -/
def eqOk (p r : Nat) (T E : Term) : Bool := tryR p r (.binary (.setp .eq 32 false) T E) (Nat.beq 1) && tryR p r T (Nat.blt · (2 ^ 32))

/-- The lines at a stage's words: the line, whether it is at the first block's window, the place of the first stage's word, and which step after the last it is for: 5 is the last itself. -/
def placeL : List (Nat × Bool × Nat × Nat) :=
  ([1418, 1756, 1817, 1878, 1939, 1413, 1417, 1749, 1810, 1871, 1932, 1754, 1815, 1876, 1937, 1738, 1798, 1859, 1920, 1731, 1791, 1852, 1913, 1736, 1796, 1857, 1918].map fun p => (p, false, 229472, 5)) ++ ([2531, 2558, 2585, 2612].map fun p => (p, true, 229472, 5)) ++
  ([2255, 2352, 2533, 2560, 2587, 2614].map fun p => (p, false, 229520, 5)) ++ ([2181, 2280, 2519, 2546, 2573, 2600].map fun p => (p, false, 229472, 0)) ++
  ([1395, 1233, 1243, 1253, 1263, 1273, 1283, 1711, 1770, 1831, 1892].map fun p => (p, false, 229520, 0))
def placeOk : Nat × Bool × Nat × Nat → Bool := fun (p, lead, b, n) => Nat.ble 24 p && Nat.blt p 6503 && (match wordOf (line p).2 with
  | some a => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || (Nat.ble 4 w && Nat.ble w 6 && match rd (bankAt p) a, termAt (lapOf w r).T p with
    | some T, some F => eqOk p r T (wordT lead b n F)
    | _, _ => false)
  | none => false)
theorem places_ok : placeL.all placeOk = true := by decide +kernel
def askOk : Nat × Bool → Bool := fun (p, full) => Nat.ble 24 p && Nat.blt p 6503 && (match askOf (line p).2 with
  | some a => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || (Nat.ble 4 w && Nat.ble w 6 && match rd (bankAt p) a, termAt (lapOf w r).T p with
    | some T, some F => eqOk p r T (phaseT full F)
    | _, _ => false)
  | none => false)
def askL : List (Nat × Bool) := ([2181, 2280, 2519, 2546, 2573, 2600].map fun p => (p, true)) ++ ([1395, 1233, 1243, 1253, 1263, 1273, 1283, 1711, 1770, 1831, 1892].map fun p => (p, false))
theorem asks_ok : askL.all askOk = true := by decide +kernel

variable {k : Job} {C : Calls} {W : World k C}
namespace World

theorem tried_rank {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h24 : 24 ≤ W.pc t i ∧ W.pc t i < 6503) {tm : Term} {P : Nat → Bool} (h : tryR (W.pc t i) (rk t) tm P = true) : P (tm.eval (W.ρ t i)) = true := by
  have T := W.way t
  unfold tryR at h
  generalize maps (W.pc t i) tm = ks at h
  simp only at h
  split at h
  swap
  · cases h
  rename_i vs hb
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h⟩ := h
  have hf := (fit hi.le hp h24).1
  obtain ⟨-, h4⟩ := bounds_ok hf.small hb
  obtain ⟨τ, h5, h6, h7⟩ := allOver_ok h h4
  have hτ : ∀ u ∈ 4 :: vs.map (·.1), W.ρ t i u = τ u := fun u hu => by
    rcases List.mem_cons.1 hu with rfl | hu
    · rw [h7 4 fun hc => ?_, hf.base 4 rfl]; · rfl
      obtain ⟨x, h8, h9⟩ := List.mem_map.1 hc
      have := List.all_eq_true.1 h1 x h8
      rw [h9] at this; cases this
    · exact (h6 u hu).symm
  rw [Bool.and_eq_true] at h5
  rw [← T.expand_ok (W.set.hmap t) hi.le rfl (T.pc_lt hi) (ks := ks) (fun x hx => ?_) 40 tm, uses_eval hτ h2]
  · exact h5.2
  · have a1 := List.all_eq_true.1 h3 x hx
    have a2 := List.all_eq_true.1 h5.1 x hx
    rw [Bool.and_eq_true] at a1 a2
    rw [blt_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq] at a2
    rw [uses_eval hτ a1.1, uses_eval hτ a1.2]; exact a2

theorem eq_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h24 : 24 ≤ W.pc t i ∧ W.pc t i < 6503) {T E : Term} (h : eqOk (W.pc t i) (rk t) T E = true) : T.eval (W.ρ t i) = E.eval (W.ρ t i) % 2 ^ 32 := by
  unfold eqOk at h
  rw [Bool.and_eq_true] at h
  have h1 := tried_rank hi hp h24 h.1
  have h2 := tried_rank hi hp h24 h.2
  rw [Nat.beq_eq] at h1
  replace h1 := h1.symm
  rw [blt_dec, decide_eq_true_eq] at h2
  simp only [Term.eval, op_eq] at h1
  split at h1
  · rename_i h3; rw [← h3, Nat.mod_eq_of_lt h2]
  · cases h1

/-- **Which word a line is at.** -/
theorem place_at {p : Nat} {lead : Bool} {b n : Nat} (hx : (p, lead, b, n) ∈ placeL) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) :
    (4 ≤ wp t ∧ wp t ≤ 6) ∧ ∃ a, wordOf (line p).2 = some a ∧ (W.st t i).val (env k t) a = some (sa (if lead then 0 else rk t) (b + 8 * ((stp W t i + n) % 6))) := by
  have h := List.all_eq_true.1 places_ok _ hx
  subst hpc
  have hb : b < 2 ^ 20 ∧ n < 10 := by
    have : ∀ x ∈ placeL, x.2.2.1 < 2 ^ 20 ∧ x.2.2.2 < 10 := by decide
    exact this _ hx
  simp only [placeOk, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
  obtain ⟨h24, h⟩ := h
  split at h
  swap
  · cases h
  rename_i a ha
  have h := List.all_eq_true.1 (List.all_eq_true.1 h (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [role hi hp h24, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨hw, h⟩ := h
  split at h
  swap
  · cases h
  rename_i T F hT hF
  have N := W.nx (List.getElem?_eq_getElem hi)
  refine ⟨hw, a, ha, ?_⟩
  rw [rd_ok N.win N.lt32 N.on.2 hT, eq_at hi hp h24 h]
  have hl := laps hw hi hp h24.2 hF
  have h4 : W.ρ t i 4 = rk t * 2 ^ 24 := (fit hi.le hp h24).1.base 4 rfl
  have hr := rk_lt t
  congr 1
  unfold wordT sa
  cases lead <;> simp only [Bool.cond_true, Bool.cond_false, addT, mulT, remT, Term.eval, op_add, op_mul, op_rem _ 6 (by decide), hl, h4, ite_true, ite_false, Bool.false_eq_true] <;> omega

/-- **Which phase a wait for a stage asks for.** -/
theorem ask_at {p : Nat} {full : Bool} (hx : (p, full) ∈ askL) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) :
    ∃ a, askOf (line p).2 = some a ∧ (W.st t i).val (env k t) a = some (if full then stp W t i / 6 % 2 else (stp W t i / 6 + 1) % 2) := by
  have h := List.all_eq_true.1 asks_ok _ hx
  subst hpc
  simp only [askOk, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
  obtain ⟨h24, h⟩ := h
  split at h
  swap
  · cases h
  rename_i a ha
  have h := List.all_eq_true.1 (List.all_eq_true.1 h (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [role hi hp h24, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨hw, h⟩ := h
  split at h
  swap
  · cases h
  rename_i T F hT hF
  have N := W.nx (List.getElem?_eq_getElem hi)
  refine ⟨a, ha, ?_⟩
  rw [rd_ok N.win N.lt32 N.on.2 hT, eq_at hi hp h24 h]
  have hl := laps hw hi hp h24.2 hF
  congr 1
  unfold phaseT
  rcases op_div (stp W t i % 12) 6 (by decide) with e | e <;>
  cases full <;> simp only [Bool.cond_true, Bool.cond_false, addT, divT, remT, Term.eval, op_add, op_rem _ 2 (by decide), hl, e, ite_true, ite_false, Bool.false_eq_true] <;> omega

/-! ## The records -/

/-- The arrivals: at the first block's word or the own, the place of the first stage's, and the bytes announced. -/
def _root_.Lachesis.MegaMoeEightGpus.arrL : List (Nat × Bool × Nat × Nat) := ([1756, 1817, 1878, 1939].map fun p => (p, false, 229472, 8704)) ++ ([1738, 1798, 1859, 1920].map fun p => (p, false, 229472, 16896)) ++ ([2531, 2558, 2585, 2612].map fun p => (p, true, 229472, 0)) ++ ([2533, 2560, 2587, 2614].map fun p => (p, false, 229520, 0))
/-- How an arrival is made: to the first block's word relaxed, to the own block's releasing. -/
abbrev _root_.Lachesis.MegaMoeEightGpus.semA (lead : Bool) : Strength (Rd × Wr) := if lead then .strong (.relaxed, .relaxed) .cluster else .strong (.relaxed, .release) .cta
theorem _root_.Lachesis.MegaMoeEightGpus.arrivals_ok : (((1418, false, 229472, 0) :: arrL).all fun (p, lead, b, x) => placeL.any (fun y => Nat.beq y.1 p && (y.2.1 == lead) && Nat.beq y.2.2.1 b && Nat.beq y.2.2.2 5) && match line p with
    | (none, .arrive sem sp _ _ (.imm 1) tx) => decide (sem = semA lead) && decide (sp = if lead then .cluster else .sp .shared) && (Nat.beq p 1418 || isAt p tx [] fun _ _ _ _ => x)
    | _ => false) = true := by decide +kernel

theorem mbar_at (W : World k C) (t : Thread k) {lead : Bool} {o : Nat} (ho : o + 8 ≤ smBytes) (h8 : o % 8 = 0) : (env k t).mbar (if lead then .cluster else .sp .shared) (sa (if lead then 0 else rk t) o) = some (mb k (if lead then ld t.1 else t.1) o) := by
  cases lead
  · exact mb_own W.set t ho h8
  · have := mb_both W.set t (c := ld t.1) (by unfold ld; omega) ho h8
    rw [show ld t.1 % 2 = 0 by unfold ld; omega] at this; exact this

/-- **An arrival at a stage's word.** -/
theorem stage_arr {p : Nat} {lead : Bool} {b x : Nat} (hx : (p, lead, b, x) ∈ (1418, false, 229472, 0) :: arrL) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) :
    ∃ sem sp y a tx vt u, line p = (none, .arrive sem sp y a (.imm 1) tx) ∧ (W.st t i).val (env k t) tx = some vt ∧ (p ≠ 1418 → vt = x) ∧
      rc = ⟨[[.acc ⟨mb k (if lead then ld t.1 else t.1) (b + 8 * ((stp W t i + 5) % 6)), .rmw (semA lead) (.mb 1 ((vt % 2 ^ 32 : Nat) : Int)) (some .ret) u⟩]], []⟩ := by
  have h := List.all_eq_true.1 arrivals_ok _ hx
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨⟨p', lead', b', n'⟩, h3, h4⟩ := List.any_eq_true.1 h1
  simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h4
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h4
  obtain ⟨-, a, h5, h6⟩ := place_at h3 hi hp hpc
  split at h2
  swap
  · cases h2
  rename_i sem sp y a' tx hl
  rw [hl] at h5
  obtain rfl : a' = a := Option.some.inj h5
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Nat.beq_eq] at h2
  obtain ⟨⟨rfl, rfl⟩, h7⟩ := h2
  obtain ⟨v, l, vn, c, vt, u, g1, g2, g3, g4, g5, g6⟩ := (W.nx hr).rec_arrive ((congrArg line hpc).trans hl) hv
  rw [h6] at g1; cases g1
  have hb : b' = 229472 ∨ b' = 229520 := by
    have : ∀ x ∈ placeL, x.2.2.1 = 229472 ∨ x.2.2.1 = 229520 := by decide
    exact this _ h3
  rw [mbar_at W t (by unfold smBytes; omega) (by omega)] at g2; cases g2
  cases g3
  have hc : c.1 = 1 := by have : mbCount (1 % 2 ^ 32) = some ⟨1, by decide⟩ := rfl; rw [this] at g4; cases g4; rfl
  refine ⟨_, _, y, a', tx, vt, u, hl, g5, fun hne => ?_, by rw [g6, hc]⟩
  have h24 : 24 ≤ p' ∧ p' < 6503 := by
    have : ∀ x ∈ placeL, 24 ≤ x.1 ∧ x.1 < 6503 := by decide
    exact this _ h3
  have := val hi hp hpc h24 _ _ (h7.resolve_left hne) (fun _ => rfl)
  rw [g5] at this; exact Option.some.inj this

/-- The waits: for a full stage or an empty one, and how. -/
def _root_.Lachesis.MegaMoeEightGpus.waitL : List (Nat × Bool × Rd × Scope) := ([2181, 2280].map fun p => (p, true, .acquire, .cluster)) ++ ([2519, 2546, 2573, 2600].map fun p => (p, true, .acquire, .cta)) ++ ([1395, 1711, 1770, 1831, 1892].map fun p => (p, false, .acquire, .cluster)) ++ ([1233, 1243, 1253, 1263, 1273, 1283].map fun p => (p, false, .relaxed, .cluster))
theorem _root_.Lachesis.MegaMoeEightGpus.waitings_ok : (waitL.all fun (p, full, o, sc) => placeL.any (fun y => Nat.beq y.1 p && (y.2.1 == false) && Nat.beq y.2.2.1 (bif full then 229472 else 229520) && Nat.beq y.2.2.2 0) && askL.any (fun y => Nat.beq y.1 p && (y.2 == full)) && match line p with
    | (none, .waitLoop o' sc' x _ .parity _ [] x' false _) => decide (o' = o) && decide (sc' = sc) && Nat.beq x x'
    | _ => false) = true := by decide +kernel

/-- **A wait for a stage**, for step `g`: full for the `g / 6 + 1`-th time, or empty for the `g / 6`-th since the start. -/
theorem stage_wait {p : Nat} {full : Bool} {o : Rd} {sc : Scope} (hx : (p, full, o, sc) ∈ waitL) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) :
    (4 ≤ wp t ∧ wp t ≤ 6) ∧ ∃ u0 u1, rc = ⟨[[.acc ⟨mb k t.1 ((if full then 229472 else 229520) + 8 * (stp W t i % 6)), .read (.strong .relaxed sc) (.test (.parity ((stp W t i / 6 + if full then 1 else 0) % 2 == 0))) u0⟩],
      [.acc ⟨mb k t.1 ((if full then 229472 else 229520) + 8 * (stp W t i % 6)), .read (.strong o sc) (.wait (.parity ((stp W t i / 6 + if full then 1 else 0) % 2 == 0))) u1⟩]], []⟩ := by
  have h := List.all_eq_true.1 waitings_ok _ hx
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h1'⟩, h2⟩ := h
  obtain ⟨⟨p', lead', b', n'⟩, h3, h4⟩ := List.any_eq_true.1 h1
  simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h4
  obtain ⟨⟨⟨rfl, rfl⟩, h4⟩, rfl⟩ := h4
  obtain ⟨⟨p'', full'⟩, h3', h4'⟩ := List.any_eq_true.1 h1'
  simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h4'
  obtain ⟨rfl, rfl⟩ := h4'
  obtain ⟨hw, a, h5, h6⟩ := place_at h3 hi hp hpc
  obtain ⟨q, h7, h8⟩ := ask_at h3' hi hp hpc
  split at h2
  swap
  · cases h2
  rename_i o' sc' x a' q' x' hint hl
  rw [hl] at h5 h7
  obtain rfl : a' = a := Option.some.inj h5
  obtain rfl : q' = q := Option.some.inj h7
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨rfl, rfl⟩, -⟩ := h2
  obtain ⟨v, l, vq, u0, u1, g1, g2, g3, g4⟩ := (W.nx hr).rec_wait ((congrArg line hpc).trans hl) hv
  rw [h6] at g1; cases g1
  rw [h8] at g3; cases g3
  have hb : b' = if full' then 229472 else 229520 := by rw [h4]; cases full' <;> rfl
  have hb' : b' = 229472 ∨ b' = 229520 := by rw [hb]; cases full' <;> simp
  have := mbar_at W t (lead := false) (o := b' + 8 * ((stp W t i + 0) % 6)) (by unfold smBytes; omega) (by omega)
  simp only [Bool.false_eq_true, ite_false] at this g2
  rw [this] at g2; cases g2
  refine ⟨hw, u0, u1, ?_⟩
  rw [g4, ← hb, Nat.add_zero]
  have : Phase.parity.odd (if full' = true then stp W t i / 6 % 2 else (stp W t i / 6 + 1) % 2) = ((stp W t i / 6 + if full' = true then 1 else 0) % 2 == 0) := by
    have := Nat.mod_two_eq_zero_or_one (stp W t i / 6)
    rw [Bool.eq_iff_iff]
    cases full' <;> simp [Phase.odd] <;> omega
  rw [this]

/-- **Such a wait has a step**, whatever it reads. -/
theorem wait_steps {p : Nat} {full : Bool} {o : Rd} {sc : Scope} (hx : (p, full, o, sc) ∈ waitL) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  have h := List.all_eq_true.1 waitings_ok _ hx
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h1'⟩, h2⟩ := h
  obtain ⟨⟨p', lead', b', n'⟩, h3, h4⟩ := List.any_eq_true.1 h1
  simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h4
  obtain ⟨⟨⟨rfl, rfl⟩, h4⟩, rfl⟩ := h4
  obtain ⟨⟨p'', full'⟩, h3', h4'⟩ := List.any_eq_true.1 h1'
  simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h4'
  obtain ⟨rfl, rfl⟩ := h4'
  obtain ⟨hw, a, h5, h6⟩ := place_at h3 hi hp hpc
  obtain ⟨q, h7, h8⟩ := ask_at h3' hi hp hpc
  split at h2
  swap
  · cases h2
  rename_i o' sc' x a' q' x' hint hl
  rw [hl] at h5 h7
  obtain rfl : a' = a := Option.some.inj h5
  obtain rfl : q' = q := Option.some.inj h7
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h2
  obtain ⟨-, rfl⟩ := h2
  have hb : b' = 229472 ∨ b' = 229520 := by rw [h4]; cases full' <;> simp
  exact (W.nx (List.getElem?_eq_getElem hi)).wait_valid ((congrArg line hpc).trans hl) h6 (mbar_at W t (lead := false) (by unfold smBytes; omega) (by omega)) h8

theorem _root_.Lachesis.MegaMoeEightGpus.commits_at : ([2255, 2352, 2364].all fun p => match line p with
    | (none, .commit _ (some m)) => isAt p m [] fun _ _ _ _ => 3
    | _ => false) = true := by decide +kernel

theorem one_signal (W : World k C) (t : Thread k) {o r : Nat} (ho : o + 8 ≤ smBytes) (h8 : o % 8 = 0) (hr : r < 2) :
    ((guard ((env k t).locate .cluster 1 (sa (rk t) o)).isSome : Option Unit).bind fun _ => (env k t).mapa (sa (rk t) o) r) = some (sa r o) ∧ (env k t).mbar .cluster (sa r o) = some (mb k (ld t.1 + r) o) := by
  have h1 : (ld t.1 + r) % 2 = r := by unfold ld; omega
  have e0 : ∀ c, adr c o = sa (c % 2) o := fun c => adr_def ..
  have e1 := W.set.both t (c := t.1) (al := 1) (o := o) rfl (by omega) (Nat.mod_one _) (Nat.mod_one _)
  have e2 := mapa_adr W t (o := o) (r := r) (by omega) hr
  have e3 := mb_both W.set t (c := ld t.1 + r) (by unfold ld; omega) ho h8
  rw [h1] at e3
  rw [e0] at e1
  rw [e0, e0, h1] at e2
  refine ⟨?_, e3⟩
  rw [e1, e2]
  simp only [Option.isSome_some, guard, ite_true, Option.pure_def, Option.bind_some]

/-- **The matrix unit's signal** goes to both blocks' words at one place. -/
theorem signals {p : Nat} (hx : p ∈ [2255, 2352, 2364]) {t : Thread k} {i o : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1)))
    {a : Src Nat} (ha : wordOf (line p).2 = some a) (hval : (W.st t i).val (env k t) a = some (sa (rk t) o)) (ho : o + 8 ≤ smBytes) (h8 : o % 8 = 0) :
    ∃ u0 u1, rc = ⟨[[.issue .commit, .issue .commit]], [[.signal (mb k (ld t.1 + 0) o) (.mb 1 0) u0], [.signal (mb k (ld t.1 + 1) o) (.mb 1 0) u1]]⟩ := by
  have h := List.all_eq_true.1 commits_at _ hx
  split at h
  swap
  · cases h
  rename_i a' m hl
  rw [hl] at ha
  obtain rfl : a' = a := Option.some.inj ha
  obtain ⟨v, vm, us, g1, g2, g3, g4⟩ := (W.nx hr).rec_commit ((congrArg line hpc).trans hl) hv
  have h24 : 24 ≤ p ∧ p < 6503 := (by decide : ∀ p ∈ [2255, 2352, 2364], 24 ≤ p ∧ p < 6503) _ hx
  have := val hi hp hpc h24 _ _ h (fun _ => rfl)
  rw [g2] at this; cases this
  rw [hval] at g1; cases g1
  obtain ⟨own, unit⟩ := rc
  simp only at g3 g4
  have e : (List.range (Nat.log2 3 + 1)).filter (Nat.testBit 3) = [0, 1] := by decide +kernel
  obtain ⟨k0, k0'⟩ := one_signal W t ho h8 (r := 0) (by decide)
  obtain ⟨k1, k1'⟩ := one_signal W t ho h8 (r := 1) (by decide)
  simp only [Env.dests, e, List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil] at g3
  simp only [Option.bind_eq_bind, Option.pure_def] at k0 k1 g3
  generalize sa (rk t) o = A at g3 k0 k1
  generalize sa 0 o = A0 at k0 k0'
  generalize sa 1 o = A1 at k1 k1'
  generalize mb k (ld t.1 + 0) o = B0 at k0' ⊢
  generalize mb k (ld t.1 + 1) o = B1 at k1' ⊢
  rw [k0, k1] at g3
  simp only [Option.bind_some, k0', k1'] at g3
  have g3 := Option.some.inj g3
  subst g3 g4
  exact ⟨_, _, rfl⟩
end World
end Lachesis.MegaMoeEightGpus
