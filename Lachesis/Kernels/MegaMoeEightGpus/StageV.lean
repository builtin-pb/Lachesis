import Kernels.MegaMoeEightGpus.StageW
import Kernels.MegaMoeEightGpus.StageO

/-! # The accumulators' words: their lines, and the numbers of their rounds -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The lines that write an accumulator's word. -/
def acW : List Nat := [226, 229, 231, 233, 1442, 2364] ++ backL
/-- The lines whose updates are at a stage's word, and the copies with a signal at a word of the first and the last part. -/
def siL : List Nat := [680, 5892, 6047] ++ fullL.map (·.1) ++ emptyL.map (·.1)
theorem acW_ok : zoneA 229568 229600 (acW ++ siL) = true := by decide +kernel
theorem si_taps : (siL.all fun p => (taps (line p).2).all fun x => decide (wordOf (line p).2 = some x.src)) = true := by decide +kernel
/-- The matrix unit's signals and the copies with one. -/
def sgL : List Nat := [680, 1413, 1417, 1480, 1484, 1497, 1501, 1541, 1546, 1560, 1565, 1603, 1607, 1616, 1620, 1731, 1736, 1749, 1754, 1791, 1796, 1810, 1815, 1852, 1857, 1871, 1876, 1913, 1918, 1932, 1937, 2072, 2084, 2255, 2267, 2352, 2364, 5892, 6047]
theorem sg_all : ((List.range len).all fun p => match line p with
    | (_, .commit ..) | (_, .cpBulk _ _ _ _ _ (some _) _ _) => sgL.any (Nat.beq p)
    | _ => true) = true := by decide +kernel
theorem sg_away : (sgL.all fun p => (acW ++ siL).any (Nat.beq p) || within restL p) = true := by decide +kernel
theorem ac_far : zoneB 229568 229600 (acW ++ siL) = true := List.all_eq_true.2 fun p hp => by
  have h := List.all_eq_true.1 sg_all p hp
  have key : sgL.any (Nat.beq p) = true → ((acW ++ siL).any (Nat.beq p) || within restL p) = true := fun h => by
    obtain ⟨q, h1, h2⟩ := List.any_eq_true.1 h
    rw [Nat.beq_eq] at h2; subst h2
    exact List.all_eq_true.1 sg_away _ h1
  generalize line p = l at h ⊢
  obtain ⟨g, i⟩ := l
  cases i with
  | commit a m => simp only at h ⊢; rw [key h]; rfl
  | cpBulk dw sw dst src sz mb cm gg => cases mb with
    | none => rfl
    | some q => simp only at h ⊢; rw [key h]; rfl
  | _ => rfl

/-- As `tryAt`, for a term of the warp, the rank and small numbers, without what branches say. -/
def tryB (p : Nat) (t : Term) (P : Nat → Bool) : Bool :=
  let e := expand [] p 40 t
  match bounds smallOf (varsOf e []) with
  | some vs => !usesLane e && (rolesAt p).all fun j => allOver (fun σ => P (e.eval σ)) vs (laneNums (j / 2) (j % 2) 0)
  | none => false

variable {k : Job} {C : Calls} {W : World k C}
theorem World.tried_base {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h24 : 24 ≤ W.pc t i ∧ W.pc t i < 6503) {tm : Term} {P : Nat → Bool} (h : tryB (W.pc t i) tm P = true) : P (tm.eval (W.ρ t i)) = true := by
  have T := W.way t
  unfold tryB at h
  simp only at h
  split at h
  swap
  · cases h
  rename_i vs hb
  rw [Bool.and_eq_true, Bool.not_eq_true'] at h
  have hf := (fit hi.le hp h24).1
  obtain ⟨h3, h4⟩ := bounds_ok hf.small hb
  have h5 := List.all_eq_true.1 h.2 (2 * wp t + rk t) (List.mem_filter.2 ⟨List.mem_range.2 (by have := W.wp_lt t; have := rk_lt t; omega), role hi hp h24⟩)
  rw [show (2 * wp t + rk t) / 2 = wp t by have := rk_lt t; omega, show (2 * wp t + rk t) % 2 = rk t by have := rk_lt t; omega] at h5
  obtain ⟨σ, h6, h7, h8⟩ := allOver_ok h5 h4
  rw [h3] at h7 h8
  rw [← T.expand_ok (W.set.hmap t) hi.le rfl (T.pc_lt hi) (ks := []) (by intro x hx; cases hx) 40 tm]
  let ρ0 : Valuation := fun u => if u = 1 ∨ u = 2 then σ u else W.ρ t i u
  rw [eval_lane (ρ' := ρ0) (fun u h1 h2 => by simp [ρ0, h1, h2]) h.1, eval_on (ρ' := σ) (a := []) fun u hu => ?_]
  · exact h6
  by_cases hu12 : u = 1 ∨ u = 2
  · simp [ρ0, hu12]
  · simp only [ρ0, hu12, ite_false]
    by_cases hv : u ∈ varsOf (expand [] (W.pc t i) 40 tm) []
    · exact (h7 u hv).symm
    · rw [h8 u hv, hf.base u (hu.resolve_right hv)]
      simp only [not_or] at hu12
      simp only [laneNums, beq_dec, hu12.1, hu12.2, decide_false, Bool.cond_false]

theorem last_far : ([680, 5892, 6047].all fun p => (wordOf (line p).2).any fun a => (rd (bankAt p) a).any fun t => tryB p t fun v => Nat.blt v (2 ^ 25) && outside 229568 229600 8 v) = true := by decide +kernel

namespace World
/-- An accumulator's word is written by its lines only. -/
theorem acc_away {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ siL) {a : Src Nat} {v : Nat} (ha : wordOf (line (W.pc t i)).2 = some a) (hv : (W.st t i).val (env k t) a = some v) : v < 2 ^ 25 ∧ outside 229568 229600 8 v = true := by
  by_cases h1 : W.pc t i ∈ [680, 5892, 6047]
  · have h2 := List.all_eq_true.1 last_far _ h1
    rw [ha] at h2
    obtain ⟨t', h3, h4⟩ := (Option.any_eq_true _ _).1 h2
    obtain ⟨tm, h5, h6⟩ := (Option.any_eq_true _ _).1 h4
    cases h3
    have h24 : 24 ≤ W.pc t i ∧ W.pc t i < 6503 := (by decide : ∀ p ∈ siL, 24 ≤ p ∧ p < 6503) _ h
    have h7 := tried_base hi hp h24 h6
    have N := W.nx (List.getElem?_eq_getElem hi)
    have h8 := rd_ok N.win N.lt32 N.on.2 h5
    rw [hv] at h8
    rw [← Option.some.inj h8, Bool.and_eq_true, blt_dec, decide_eq_true_eq] at h7
    exact h7
  · have : ∀ p ∈ siL, p ∉ [680, 5892, 6047] → ∃ b ∈ [229472, 229520], ∃ l ∈ [true, false], (p, l, b, 5) ∈ placeL := by decide
    obtain ⟨b, hb, l, -, h2⟩ := this _ h h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    obtain ⟨-, a', h3, h4⟩ := place_at h2 hi hp rfl
    rw [ha] at h3; cases h3
    rw [hv] at h4; cases h4
    have := rk_lt t
    have h5 : (stp W t i + 5) % 6 < 6 := Nat.mod_lt _ (by decide)
    generalize (stp W t i + 5) % 6 = x at h5
    have hr : (if l = true then 0 else rk t) < 2 := by split <;> omega
    generalize (if l = true then 0 else rk t) = r at hr
    simp only [sa, outside, Bool.and_eq_true, Bool.or_eq_true, ble_dec, decide_eq_true_eq]
    omega
end World
end Lachesis.MegaMoeEightGpus
