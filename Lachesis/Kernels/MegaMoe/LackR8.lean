import Kernels.MegaMoe.LackR7

/-! # Whom a stage's wait lacks -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

/-- A table's entry says that from `lo` to `hi` of the round's steps are over. -/
def standIn (w r p lo hi : Nat) : Bool := match standAt (walkOf w r).T p with
  | some (.is J) => Nat.ble lo J && Nat.ble J hi
  | some (.by_ _ R d) => R.all fun y => Nat.ble lo (y + d) && Nat.ble (y + d) hi
  | some .dead => true
  | none => false
/-- The entries of the waits. -/
theorem stands_waits : ([(4, 0), (4, 1), (5, 0), (5, 1), (6, 0), (6, 1)].all fun (w, r) => (midL w r).all (fun p => bif Nat.beq p (lpOf w r).K then standIn w r p 16 16 else standIn w r p 0 15 && (stLs w r ++ [1437, 1443, 1483, 2096]).any (Nat.beq p) && (!Nat.beq p 2096 || standIn w r p 0 0)) && (stLs w r).all (fun p => bif Nat.ble 5873 p then standIn w r p 0 4 && within (exitOf w r).2.2.2 p else (midL w r).any (Nat.beq p) && !Nat.beq p (lpOf w r).K) && ((taskLs.all fun p => !within (exitOf w r).2.2.2 p || !(roleAt p).testBit (2 * w + r) || (stLs w r).any (Nat.beq p) && Nat.ble 5873 p || Nat.beq p 2343 && Nat.beq w 6 && Nat.beq r 0 && standIn w r p 0 0))) = true := by decide +kernel
/-- Where the letter's slot has been freed. -/
def freedAt (w r p : Nat) (x : Int) : Bool := match tab (lpOf w r).lK p, tab (lpOf w r).lA p with
  | some a, some b => decide (a - b = x)
  | _, _ => false
theorem freed_waits : (conL.all fun (w, r) => freedAt w r (exitOf w r).2.1 1 && (midL w r).all fun p => bif Nat.beq p (lpOf w r).K then freedAt w r p 0 else bif Nat.beq p 2940 then freedAt w r p 1 else freedAt w r p 0) = true := by decide +kernel
theorem steps_in : (stepLs.all fun p => Nat.ble 24 p && [(4, 0), (4, 1), (5, 0), (5, 1), (6, 0), (6, 1)].all fun (w, r) => !(roleAt p).testBit (2 * w + r) || (stLs w r).any (Nat.beq p)) = true := by decide +kernel

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
theorem stand_steps {t : Thread k} (hw : 4 ≤ wp t ∧ wp t ≤ 6) {i lo hi : Nat} (hi' : i < (W.runs t).length) (hp : W.Past t i) (h : standIn (wp t) (rk t) (W.pc t i) lo hi = true) : ∃ J, lo ≤ J ∧ J ≤ hi ∧ stp W t i + 16 = 16 * rnd W t i + J := by
  unfold standIn at h
  split at h
  · rename_i J hs
    obtain ⟨J', h1, h2⟩ := stands hw hi' hp hs
    obtain rfl : J' = J := h1
    simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h
    exact ⟨_, h.1, h.2, h2⟩
  · rename_i vs R d hs
    obtain ⟨J', ⟨y, h1, -, rfl⟩, h2⟩ := stands hw hi' hp hs
    have := List.all_eq_true.1 h y h1
    simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at this
    exact ⟨_, this.1, this.2, h2⟩
  · rename_i hs
    obtain ⟨J', h1, -⟩ := stands hw hi' hp hs
    exact h1.elim
  · cases h
theorem slot_freed {t : Thread k} {i : Nat} {x : Int} (hi : i < (W.runs t).length) (h : freedAt (wp t) (rk t) (W.pc t i) x = true) : (rnd W t i : Int) - cnt (W.st t) (lp t).A i = x := by
  unfold freedAt at h
  split at h
  · rename_i a b h1 h2
    have T := W.way t
    have e1 := T.pot (lp1 t).hK hi.le (T.pc_lt hi) h1
    have e2 := T.pot (lp2 t).hA hi.le (T.pc_lt hi) h2
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e1 e2
    have h := of_decide_eq_true h
    unfold rnd; omega
  · cases h

/-- **The rounds whose slot a lane has freed had tasks.** -/
theorem live_at {t : Thread k} (hc : Con t) {i r c : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hr : r < cnt (W.st t) (lp t).A i) (hcc : ld t.1 = ld c) : Live W c r := fun r' h => by
  obtain ⟨y, h1, h2⟩ := heard_task hc hi hp (show r' < _ by omega)
  exact ⟨t.1, y, hcc, h1, h2⟩

theorem steps_st {t : Thread k} {i : Nat} (hw : 4 ≤ wp t ∧ wp t ≤ 6) (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ stepLs) : W.pc t i ∈ stLs (wp t) (rk t) := by
  have h1 := List.all_eq_true.1 steps_in _ h
  rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h1
  have h2 : ([(wp t, rk t)].all fun (w, r) => !(roleAt (W.pc t i)).testBit (2 * w + r) || (stLs w r).any (Nat.beq (W.pc t i))) = true := of_loops (P := fun w r => ([(w, r)].all fun (w, r) => !(roleAt (W.pc t i)).testBit (2 * w + r) || (stLs w r).any (Nat.beq (W.pc t i))) = true) (by simpa using h1.2) hw (rk_lt t)
  simp only [List.all_cons, List.all_nil, Bool.and_true, role hi hp h1.1, Bool.not_true, Bool.false_or] at h2
  obtain ⟨p, h3, h4⟩ := List.any_eq_true.1 h2
  rw [Nat.beq_eq] at h4; exact h4 ▸ h3

/-- **A lane at a wait for a stage**: in its round, whose slot it has freed; or at the end, behind its loop. -/
theorem at_stage {t : Thread k} (hw : 4 ≤ wp t ∧ wp t ≤ 6) {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ stLs (wp t) (rk t)) :
    (W.pc t i < 5873 ∧ W.pc t i ∈ midL (wp t) (rk t) ∧ W.pc t i ≠ (lp t).K ∧ cnt (W.st t) (lp t).A i = rnd W t i ∧ ∃ J < 16, stp W t i + 16 = 16 * rnd W t i + J) ∨
      5873 ≤ W.pc t i ∧ within (exitS t) (W.pc t i) = true ∧ cnt (W.st t) (lp t).A i + 1 = rnd W t i ∧ ∃ J < 5, stp W t i + 16 = 16 * rnd W t i + J := by
  have hc : Con t := ⟨hw.1, by omega⟩
  have h1 := stands_waits
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h1
  have h2 : ((midL (wp t) (rk t)).all (fun p => bif Nat.beq p (lpOf (wp t) (rk t)).K then standIn (wp t) (rk t) p 16 16 else standIn (wp t) (rk t) p 0 15 && (stLs (wp t) (rk t) ++ [1437, 1443, 1483, 2096]).any (Nat.beq p) && (!Nat.beq p 2096 || standIn (wp t) (rk t) p 0 0)) = true) ∧ (stLs (wp t) (rk t)).all (fun p => bif Nat.ble 5873 p then standIn (wp t) (rk t) p 0 4 && within (exitOf (wp t) (rk t)).2.2.2 p else (midL (wp t) (rk t)).any (Nat.beq p) && !Nat.beq p (lpOf (wp t) (rk t)).K) = true :=
    of_loops (P := fun w r => ((midL w r).all (fun p => bif Nat.beq p (lpOf w r).K then standIn w r p 16 16 else standIn w r p 0 15 && (stLs w r ++ [1437, 1443, 1483, 2096]).any (Nat.beq p) && (!Nat.beq p 2096 || standIn w r p 0 0)) = true) ∧ (stLs w r).all (fun p => bif Nat.ble 5873 p then standIn w r p 0 4 && within (exitOf w r).2.2.2 p else (midL w r).any (Nat.beq p) && !Nat.beq p (lpOf w r).K) = true)
      ⟨h1.1.1, h1.2.1.1, h1.2.2.1.1, h1.2.2.2.1.1, h1.2.2.2.2.1.1, h1.2.2.2.2.2.1⟩ hw (rk_lt t)
  have h3 := List.all_eq_true.1 h2.2 _ h
  by_cases h58 : 5873 ≤ W.pc t i
  · right
    rw [show Nat.ble 5873 (W.pc t i) = true by rw [ble_dec]; simpa using h58, Bool.cond_true, Bool.and_eq_true] at h3
    obtain ⟨J, -, j1, j2⟩ := stand_steps hw hi hp h3.1
    obtain ⟨n, j, k1, -, k3, k4, k5, k6⟩ := heard_end hc hi.le hp h3.2
    have h4 := con_all (P := fun w r => freedAt w r (exitOf w r).2.1 1) (by
      have := freed_waits
      simp only [List.all_eq_true, Bool.and_eq_true] at this ⊢
      exact fun x hx => (this x hx).1) W hc
    have h5 := slot_freed (W := W) (i := j) (k3.trans hi) (x := 1) (by rw [k4]; exact h4)
    exact ⟨h58, h3.2, by omega, J, by omega, j2⟩
  · left
    rw [show Nat.ble 5873 (W.pc t i) = false by rw [ble_dec]; simpa using h58, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true', beq_dec, decide_eq_false_iff_not] at h3
    obtain ⟨p, h4, h5⟩ := List.any_eq_true.1 h3.1
    rw [Nat.beq_eq] at h5; subst h5
    have h6 := List.all_eq_true.1 h2.1 _ h4
    have hK : Nat.beq (W.pc t i) (lpOf (wp t) (rk t)).K = false := by rw [beq_dec]; exact decide_eq_false h3.2
    rw [hK, Bool.cond_false, Bool.and_eq_true, Bool.and_eq_true] at h6
    obtain ⟨J, -, j1, j2⟩ := stand_steps hw hi hp h6.1.1
    have h7 := con_all (P := fun w r => (midL w r).all fun p => bif Nat.beq p (lpOf w r).K then freedAt w r p 0 else bif Nat.beq p 2940 then freedAt w r p 1 else freedAt w r p 0) (by
      have := freed_waits
      simp only [List.all_eq_true, Bool.and_eq_true] at this ⊢
      exact fun x hx => (this x hx).2) W hc
    have h8 := List.all_eq_true.1 h7 _ h4
    have h9 : W.pc t i ≠ 2940 := fun h9 => by
      rw [h9] at h4
      exact absurd h4 (of_loops (P := fun w r => 2940 ∉ midL w r) (by decide) hw (rk_lt t))
    rw [hK, Bool.cond_false, show Nat.beq (W.pc t i) 2940 = false by rw [beq_dec]; exact decide_eq_false h9, Bool.cond_false] at h8
    have := slot_freed hi h8
    exact ⟨by omega, h4, h3.2, by omega, J, by omega, j2⟩

theorem mids_no43 (t : Thread k) (hw : 4 ≤ wp t ∧ wp t ≤ 6) : 2343 ∉ midL (wp t) (rk t) := of_loops (P := fun w r => 2343 ∉ midL w r) (by decide) hw (rk_lt t)

variable (S : W.Stopped) (O : Past0 W)
include S O

/-- A loader waits for an empty stage: the matrix unit or the relay is not through its step five before. -/
theorem no_empty {t : Thread k} {i : Nat} (h : W.Real t i) (hw : wp t = 4 ∨ wp t = 5) (hpc : W.pc t i ∈ stepLs) :
    ∃ u iu, W.Real u iu ∧ wp u = 6 ∧ ld u.1 = ld t.1 ∧ stp W u iu + 5 ≤ stp W t i ∧ W.pc u iu ≠ 2343 := by
  by_contra hcon
  push Not at hcon
  have TN := told_all_right W
  have hw' : 4 ≤ wp t ∧ wp t ≤ 6 := by omega
  obtain ⟨-, j, a, h, hno⟩ := h
  have hc148 := W.set.cta t
  have hst := steps_st hw' h.lt h.past hpc
  have hd : decide (wp t = 6) = false := by simp; omega
  have hlap : lapW (wp t) (stp W t i) = stp W t i / 5 := by unfold lapW; rw [ite_eq_right (by omega)]
  have h1 := halt_stage S h hno hw' hst
  rw [hd, hlap] at h1
  rcases h1 with ⟨m, h1, h2⟩ | h1
  · -- the lap before
    have e1 : (stp W t i - 5) % 5 = stp W t i % 5 ∧ (stp W t i - 5) / 5 = m ∧ 5 ≤ stp W t i := by omega
    refine h2 ?_
    rw [← e1.1, ← e1.2.1]
    have hL : Live W t.1 ((stp W t i - 5) / 16) := by
      refine live_at ⟨hw'.1, by omega⟩ h.lt.le h.past ?_ rfl
      rcases at_stage hw' h.lt h.past hst with ⟨-, -, -, g1, J, g2, g3⟩ | ⟨-, -, g1, J, g2, g3⟩ <;> omega
    have key : ∀ c, ld c = ld t.1 → Passed W c 6 (stp W t i - 5) := fun c hcc => by
      refine passed_of S O (by decide) (fun r hr => ?_) fun u iu g1 g2 g3 g4 => ?_
      · obtain ⟨c', y, k1, k2⟩ := hL r hr; exact ⟨c', y, k1.trans hcc.symm, k2⟩
      · by_contra hle
        rw [hcon u iu g1 g3 (by rw [g2]; exact hcc) (by omega)] at g4
        exact mids_no43 u (by omega) g4
    exact stage_empty hc148 (key _ (by unfold ld; omega)) fun _ => key _ rfl
  · -- the lap itself
    have hF : ∃ a, (stageP W).arr ⟨false, t.1, stp W t i % 5⟩ (stp W t i / 5) (t.1.val % 2) a := by
      refine h1 _ ?_
      simp only [stageP, Bool.false_eq_true, ite_false]
      split <;> simp [Mode.slots] <;> omega
    obtain ⟨a1, ha1⟩ := hF
    obtain ⟨-, q, hq, -⟩ := empty_after TN ha1
    rw [show (if t.1.val % 2 = 0 then ld t.1.val else t.1.val) = t.1.val by split <;> [(unfold ld; omega); rfl]] at hq
    obtain ⟨-, t', i', g', o, sc, v, b1, b2, b3, b4, b5, ⟨b6, b7⟩, b8⟩ := wait_full.1 hq
    rw [b6] at b3
    obtain ⟨u, iu, x, a2, i0, c1, c2, c3, c4, c5, c6, -⟩ := full_heard b8 b6 b3 b4 le_rfl rfl (j := if wp t = 4 then 0 else 1) (by split <;> decide) (by split <;> intro h <;> cases h)
    have hj2 : (if wp t = 4 then 0 else 1) ≠ 2 := by split <;> decide
    rw [ite_eq_right hj2] at c5 c6
    have hm : Mate u t := ⟨by rw [c5]; exact Fin.ext b2, by rw [c6]; rcases hw with h | h <;> simp [h]⟩
    have := h.ahead' hm (List.mem_append_left _ c3) c1 c2 rfl ((by decide : ∀ y ∈ fullL, 24 ≤ y.1) _ c3) hw'
    omega

/-- The relay, or the matrix unit, waits for a full stage: a loader of its block is not through the step, or, for the first block's, the relay. -/
theorem no_full {t : Thread k} {i : Nat} (h : W.Real t i) (hw : wp t = 6) (hpc : W.pc t i ∈ stepLs) :
    ∃ u iu, W.Real u iu ∧ (wp u = 4 ∨ wp u = 5 ∨ rk t = 0 ∧ wp u = 6 ∧ rk u = 1) ∧ ld u.1 = ld t.1 ∧ stp W u iu ≤ stp W t i := by
  by_contra hcon
  push Not at hcon
  have TN := told_all_right W
  have hw' : 4 ≤ wp t ∧ wp t ≤ 6 := by omega
  obtain ⟨-, j, a, h, hno⟩ := h
  have hc148 := W.set.cta t
  have hst := steps_st hw' h.lt h.past hpc
  have hd : decide (wp t = 6) = true := by simp; omega
  have hlap : lapW (wp t) (stp W t i) = stp W t i / 5 + 1 := by unfold lapW; rw [ite_eq_left hw]
  have h1 := halt_stage S h hno hw' hst
  rw [hd, hlap] at h1
  have at_ := at_stage hw' h.lt h.past hst
  have h58 : W.pc t i < 5873 := by
    rw [hw] at hst
    have : ∀ r < 2, ∀ p ∈ stLs 6 r, p < 5873 := by decide
    exact this _ (rk_lt t) _ hst
  rcases h1 with ⟨m, h1, h2⟩ | h1
  · obtain rfl : m = stp W t i / 5 := by omega
    refine h2 ?_
    have hL : Live W t.1 (stp W t i / 16) := by
      refine live_at ⟨hw'.1, by omega⟩ h.lt.le h.past ?_ rfl
      rcases at_ with ⟨-, -, -, g1, J, g2, g3⟩ | ⟨g0, -⟩ <;> omega
    have key : ∀ c w, ld c = ld t.1 → (w = 4 ∨ w = 5 ∨ rk t = 0 ∧ w = 6 ∧ c % 2 = 1) → Passed W c w (stp W t i) := fun c w hcc hwc => by
      refine passed_of S O (by omega) (fun r hr => ?_) fun u iu g1 g2 g3 g4 => ?_
      · obtain ⟨c', y, k1, k2⟩ := hL r hr; exact ⟨c', y, k1.trans hcc.symm, k2⟩
      · by_contra hle
        have hru : rk u = c % 2 := by unfold rk; rw [g2]
        exact absurd (hcon u iu g1 (by rw [g3, hru]; exact hwc) (by rw [g2]; exact hcc)) (by omega)
    refine stage_full hc148 (key _ 4 rfl (.inl rfl)) (key _ 5 rfl (.inr (.inl rfl))) fun h0 => key _ 6 (by unfold ld; omega) (.inr (.inr ⟨h0, rfl, by omega⟩))
  · obtain ⟨a1, ha1⟩ := h1 0 (by simp only [stageP, ite_true]; split <;> simp [Mode.slots])
    rcases full_after TN ha1 with ⟨⟨q, hq, -⟩, -⟩ | ⟨-, h2, -⟩
    swap
    · cases h2
    obtain ⟨-, t', i', g', o, sc, v, b1, b2, b3, b4, b5, ⟨b6, b7⟩, b8⟩ := wait_empty.1 hq
    obtain ⟨⟨u, iu, a2, i0, c1, c2, c3, c4, c5, c6, c7, -⟩, c8⟩ := empty_heard b8 b6 b3 b4 (g' := stp W t i) (by omega) (by omega)
    have hr' : rk t' = rk t := by unfold rk; rw [b2]
    have hld : ld t'.1 = ld t.1 := by rw [b2]
    rcases (show rk t = 0 ∨ rk t = 1 by have := rk_lt t; omega) with h0 | h0
    · have hm : Mate u t := ⟨block_eq (by rw [c5, h0]) (by rw [c6, hld]), by rw [c7, hw]⟩
      have hx : (W.pc u iu, 0) ∈ fullL ++ emptyL := by rcases c3 with h | h <;> rw [h] <;> decide
      have := h.ahead' hm hx c1 c2 rfl (by rcases c3 with h | h <;> rw [h] <;> decide) hw'
      omega
    · obtain ⟨u, iu, a2, d1, d2, d3, d4, d5, d6, -⟩ := c8 (by rw [hr', h0])
      have hm : Mate u t := ⟨by rw [d5]; exact Fin.ext b2, by rw [d6, hw]⟩
      have := h.ahead' hm (List.mem_append_right _ ((by decide : ∀ p ∈ [2487, 2514, 2541, 2568], (p, 1) ∈ emptyL) _ d3)) d1 d2 rfl ((by decide : ∀ p ∈ [2487, 2514, 2541, 2568], 24 ≤ p) _ d3) hw'
      omega
end World
end Lachesis.MegaMoe
