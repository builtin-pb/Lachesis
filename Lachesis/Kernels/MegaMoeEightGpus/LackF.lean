import Kernels.MegaMoeEightGpus.LackD

/-! # Whom a wait for a stage lacks -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v : Thread k} {i j n g : Nat} {a : Access Loc Empty .thread}

namespace World
/-! ## Nobody is ahead -/
/-- Of the four warps: its elections for a step's work, against its waits for stages. -/
def _root_.Lachesis.MegaMoeEightGpus.elOf (w r : Nat) : List Nat × List (Nat × Nat × Int) := bif Nat.beq w 4 then ([1399], laElect) else bif Nat.beq w 5 then ([1715, 1774, 1835, 1896], lbElect) else bif Nat.beq r 0 then ([2248, 2345], mmElect) else ([2523, 2550, 2577, 2604], reElect)
theorem _root_.Lachesis.MegaMoeEightGpus.elOf_ok {w r : Nat} (hw : 4 ≤ w ∧ w ≤ 6) (hr : r < 2) : tabX (metOf w r).1 [] (elOf w r).2 (vs (elOf w r).1 (stLs w r)) = true ∧ (metOf w r).1.testBit (2 * w + r) = true ∧ (elOf w r).1.Nodup ∧ (stLs w r).Nodup ∧ (∀ K ∈ (elOf w r).1, together K = true ∧ (line K).2.mask.isSome ∧ waitK (line K).2 = false) ∧
    (∀ q ∈ stLs w r, q < 6503 ∧ ∃ x, tab (elOf w r).2 q = some x ∧ x ≤ 0) ∧ ∀ y ∈ fullL ++ emptyL, (roleAt y.1).testBit (2 * w + r) = true → tab (elOf w r).2 y.1 = some 0 := by
  have key : ∀ w r, ((elOf w r).2.all fun x => decide (x.2.2 ≤ 0)) = true → ((stLs w r).all fun q => Nat.blt q 6503 && (tab (elOf w r).2 q).isSome) = true → ∀ q ∈ stLs w r, q < 6503 ∧ ∃ x, tab (elOf w r).2 q = some x ∧ x ≤ 0 := fun w r h1 h2 q hq => by
    have h3 := List.all_eq_true.1 h2 q hq
    simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at h3
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h3.2
    obtain ⟨_, _, h4, -⟩ := tab_in hx
    exact ⟨h3.1, x, hx, of_decide_eq_true (List.all_eq_true.1 h1 _ h4)⟩
  exact of_loops (P := fun w r => tabX (metOf w r).1 [] (elOf w r).2 (vs (elOf w r).1 (stLs w r)) = true ∧ (metOf w r).1.testBit (2 * w + r) = true ∧ (elOf w r).1.Nodup ∧ (stLs w r).Nodup ∧ (∀ K ∈ (elOf w r).1, together K = true ∧ (line K).2.mask.isSome ∧ waitK (line K).2 = false) ∧
    (∀ q ∈ stLs w r, q < 6503 ∧ ∃ x, tab (elOf w r).2 q = some x ∧ x ≤ 0) ∧ ∀ y ∈ fullL ++ emptyL, (roleAt y.1).testBit (2 * w + r) = true → tab (elOf w r).2 y.1 = some 0)
    ⟨⟨laElect_ok, by decide, by decide, by decide, by decide +kernel, key _ _ (by decide) (by decide), by decide +kernel⟩, ⟨laElect_ok, by decide, by decide, by decide, by decide +kernel, key _ _ (by decide) (by decide), by decide +kernel⟩,
      ⟨lbElect_ok, by decide, by decide, by decide, by decide +kernel, key _ _ (by decide) (by decide), by decide +kernel⟩, ⟨lbElect_ok, by decide, by decide, by decide, by decide +kernel, key _ _ (by decide) (by decide), by decide +kernel⟩,
      ⟨mmElect_ok, by decide, by decide, by decide, by decide +kernel, key _ _ (by decide) (by decide), by decide +kernel⟩, ⟨reElect_ok, by decide, by decide, by decide, by decide +kernel, key _ _ (by decide) (by decide), by decide +kernel⟩⟩ hw hr
/-- **No mate has done more of the steps' work than a lane that rests at a wait for a stage has waited for.** -/
theorem Rests.behind (h : W.Rests t i) (hw : 4 ≤ wp t ∧ wp t ≤ 6) (hpc : W.pc t i ∈ stLs (wp t) (rk t)) (hm : Mate u t) {iu q : Nat} (hx : (W.pc u iu, q) ∈ fullL ++ emptyL) (hi : iu < (W.runs u).length) (hp : W.Past u iu) : stp W u iu ≤ stp W t i := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := elOf_ok hw (rk_lt t)
  obtain ⟨h65, x, hx1, hx2⟩ := k6 _ hpc
  have e1 : wp u = wp t := hm.2
  have e2 : rk u = rk t := by unfold rk; rw [hm.1]
  have h24 : 24 ≤ W.pc u iu ∧ W.pc u iu < 6503 := (by decide : ∀ y ∈ fullL ++ emptyL, 24 ≤ y.1 ∧ y.1 < 6503) _ hx
  have h1 := vs_at (W := W) (t := t) k1 k3 k4 k2 shuns_nil (Stands.lt (.inl h)).le (Stands.past (.inl h)) hx1 h65
  have h2 := vs_at (W := W) (t := u) k1 k3 k4 (by rw [e1, e2]; exact k2) shuns_nil hi.le hp (k7 _ hx (by have := role hi hp h24; rwa [e1, e2] at this)) h24.2
  have h3 := h.ahead hm k3 k5 hi.le hp
  have h4 : stp W u iu = cntL (stLs (wp t) (rk t)) (W.st u) iu := by unfold stp; rw [e1, e2]
  have h5 : stp W t i = cntL (stLs (wp t) (rk t)) (W.st t) i := rfl
  omega

/-! ## Rounds and steps, for both blocks -/
theorem posted_all {c x y : Nat} (h : W.Posted c n x y) {x' : Nat} (hx : x' < 8) : ∃ y', W.Posted c n x' y' := by
  obtain ⟨u, iu, h1, h2, h3, h4, h5, h6, T, tm, h7, -⟩ := h
  have hl : T.length = 8 := (by decide : ∀ y ∈ taskT8, y.2.length = 8) _ h7
  exact ⟨_, u, iu, h1, h2, h3, h4, h5, h6, T, _, h7, List.getElem?_eq_getElem (show x' < T.length by omega), rfl⟩
/-- A round told to one block has begun for the other after as many steps, and lasts there as long, if it is told there too, and else has the longest count. -/
theorem begins_le (S : Sums W) {c c' x y : Nat} (h : W.Posted c n x y) (hc : ld c = ld c') : (∀ m ≤ n, begins W c m = begins W c' m) ∧ begins W c (n + 1) ≤ begins W c' (n + 1) := by
  have pair : ∀ m, (∃ y, W.Posted c m 7 y) → (∃ y, W.Posted c' m 7 y) → lenAt W c m = lenAt W c' m := fun m ⟨y, h1⟩ ⟨y', h2⟩ => by
    obtain rfl := post_pair S h1 h2 hc
    unfold lenAt
    by_cases hy : y = 3072
    · subst hy; rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right fun h => hy (posted_one h1 h), ite_eq_right fun h => hy (posted_one h2 h)]
  have low : ∀ m < n, lenAt W c m = lenAt W c' m := fun m hm => by
    obtain ⟨_, _, _, -, h1⟩ := posted_down S h hm (c' := c) rfl
    obtain ⟨_, _, _, -, h2⟩ := posted_down S h hm hc.symm
    exact pair m (posted_all h1.1 (by decide)) (posted_all h2.1 (by decide))
  have upto : ∀ m ≤ n, begins W c m = begins W c' m := fun m => by
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro hm; simp only [begins, stepsTo] at ih ⊢; rw [ih (by omega), low m (by omega)]
  refine ⟨upto, ?_⟩
  have h1 := upto n le_rfl
  have h2 : lenAt W c n ≤ lenAt W c' n := by
    by_cases h' : ∃ y, W.Posted c' n 7 y
    · exact (pair n (posted_all h (by decide)) h').le
    · have : lenAt W c' n = 56 := by unfold lenAt; rw [ite_eq_right fun h => h' ⟨_, h⟩]
      rcases len_two W c n with h | h <;> omega
  simp only [begins, stepsTo] at h1 ⊢
  omega

/-- That an entry of the table of steps is one of a round's first six. -/
def _root_.Lachesis.MegaMoeEightGpus.firstSix : Option Stand → Bool
  | some (.at_ J) => Nat.ble J 5
  | _ => false
theorem _root_.Lachesis.MegaMoeEightGpus.firstSix_is {x : Option Stand} (h : firstSix x = true) : ∃ J ≤ 5, x = some (.at_ J) := by
  unfold firstSix at h; split at h
  · exact ⟨_, by rwa [ble_dec, decide_eq_true_eq] at h, rfl⟩
  · cases h
theorem _root_.Lachesis.MegaMoeEightGpus.st_where {w r : Nat} (hw : 4 ≤ w ∧ w ≤ 6) (hr : r < 2) : ∀ q ∈ stLs w r, 24 ≤ q ∧ q < 6503 ∧ q ≠ (lpOf w r).K ∧ (within (byeOf w r).D q = true ∨ w = 4 ∧ within (byeOf w r).S q = true ∧ firstSix (standAt (walkOf w r).T q) = true) :=
  of_loops (P := fun w r => ∀ q ∈ stLs w r, 24 ≤ q ∧ q < 6503 ∧ q ≠ (lpOf w r).K ∧ (within (byeOf w r).D q = true ∨ w = 4 ∧ within (byeOf w r).S q = true ∧ firstSix (standAt (walkOf w r).T q) = true))
    (by decide +kernel) hw hr
/-- What an entry of the table of steps says of a wait in a loop: that the step waited for is one of the round's. -/
def _root_.Lachesis.MegaMoeEightGpus.stillIn : Option Stand → Bool
  | some (.by_ _ R d) => [56, 24].all fun M => (R M).all fun x => Nat.blt (x + d) M
  | _ => false
theorem _root_.Lachesis.MegaMoeEightGpus.st_in {w r : Nat} (hw : 4 ≤ w ∧ w ≤ 6) (hr : r < 2) : ∀ q ∈ stLs w r, within (byeOf w r).D q = true → stillIn (standAt (walkOf w r).T q) = true :=
  of_loops (P := fun w r => ∀ q ∈ stLs w r, within (byeOf w r).D q = true → stillIn (standAt (walkOf w r).T q) = true) (by decide +kernel) hw hr

/-- **Where a lane at a wait for a stage is**: in a round that has a task, before one of its steps; or, the tokens' loader, behind its loop, for one of six steps more. -/
theorem at_stage (S : W.Stopped) (hw : 4 ≤ wp t ∧ wp t ≤ 6) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i ∈ stLs (wp t) (rk t)) : ∃ n y, rnd W t i = n + 1 ∧ W.Posted t.1 n 0 y ∧ begins W t.1 n ≤ stp W t i ∧
    (y ≠ 0 ∧ stp W t i < begins W t.1 (n + 1) ∨ y = 0 ∧ wp t = 4 ∧ stp W t i ≤ begins W t.1 n + 5) := by
  have hc : Con t := ⟨hw.1, by omega⟩
  obtain ⟨a1, a2, a3, a4⟩ := st_where hw (rk_lt t) _ hpc
  rcases a4 with a4 | ⟨w4, a4, a5⟩
  · obtain ⟨n, y, h1, h2, h3⟩ := heard_task hc hi hp a4
    have h4 := st_in hw (rk_lt t) _ hpc a4
    cases hs : standAt (walkOf (wp t) (rk t)).T (W.pc t i) with
    | none => rw [hs] at h4; cases h4
    | some s =>
      rw [hs] at h4
      have h5 := stands hw hi.le hp a2 hs
      cases s with
      | by_ vs R d =>
        obtain ⟨n', x, h6, h7, -, h8⟩ := h5
        obtain rfl : n' = n := by omega
        have h9 : x + d < lenAt W t.1 n' := by
          have h9 := List.all_eq_true.1 h4 (lenAt W t.1 n') (by rcases len_two W t.1 n' with h | h <;> rw [h] <;> decide)
          have := List.all_eq_true.1 h9 x h7
          rwa [blt_dec, decide_eq_true_eq] at this
        have h8 : stp W t i = begins W t.1 n' + (x + d) := h8
        refine ⟨n', y, h1, h3, by omega, .inl ⟨h2, ?_⟩⟩
        simp only [begins, stepsTo] at h8 ⊢
        omega
      | _ => cases h4
  · obtain ⟨J, hJ, a5⟩ := firstSix_is a5
    obtain ⟨m, n, h1, h2, h3, h4, h7⟩ := heard_end hc hi hp a4
    obtain ⟨n', h5, h6⟩ := stands hw hi.le hp a2 a5
    obtain rfl : n' = n := by omega
    have h6 : stp W t i = begins W t.1 n' + J := h6
    exact ⟨n', 0, h7, h4, by omega, .inr ⟨rfl, w4, by omega⟩⟩
end World
end Lachesis.MegaMoeEightGpus
