import Kernels.MegaMoeEightGpus.DataMat
import Kernels.MegaMoeEightGpus.DataRead
import Kernels.MegaMoeEightGpus.DataCopy
import Kernels.MegaMoeEightGpus.LoadV
import Kernels.MegaMoeEightGpus.DataTurn
import Kernels.MegaMoeEightGpus.DataFirst

/-! # A matrix unit's read in a step, and the copy that it reads from -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

namespace World
section
variable {r : W.E} {c n q : Nat} {own second : Bool} {b s e h : Nat}

/-- **What the matrix unit has in a step of a byte of the stages is a take of that step.** -/
theorem step_take (F : Finished W) (TA : ToldAll W) (S : W.Step r c n q own second b s e h) {o : Nat} (ho : 47104 ≤ o ∧ o < 228352) (hin : W.H.In r (sm k c o)) :
    ∃ (j : Nat) (t : Thread k) (i δ : Nat) (i0 : W.E) (b0 : Access Loc W.E .unit) (a : AsyncOp), (3 ≤ j ∧ j ≤ 6) ∧ W.InStage t.1 (begins W t.1 n + q) j o ∧ Takes W c (begins W t.1 n + q) r t i δ i0 b0 a ∧ ld c = t.1 ∧ W.Tasked t.1 n (kindOf own second) b s ∧ Old W r := by
  have TN := F.totals.toSums
  obtain ⟨⟨i0, t, i, jt, y, x, h0, hr, hw, hst, hc, T0, he, hh⟩, hq⟩ := S
  have hri : ¬W.H.IsInit r := by rintro ⟨_, _, h⟩; rw [hr] at h; cases h
  have hm : W.H.IsMemOp r := by
    rcases x with ⟨f, op⟩
    cases op <;> first | (left; simp [Exec.Reads, Exec.acc?, hr, Op.reads]; done) | (right; simp [Exec.Writes, Exec.acc?, hr, Op.writes]; done)
  have hold : Old W r := ⟨t, i, ⟨i0, jt, y, h0, .inr (by simp [Exec.issueOf, hr])⟩, never_5803 (by omega) (ev_lt h0).le (past_of h0)⟩
  obtain ⟨j1, hj1, ⟨t1, i1, i2, b1, g1, r1, F1⟩ | ⟨t1, i1, δ, g, i2, b1, a, r1, T⟩⟩ := stage_use TN TA hin hri hm ho.1 ho.2 fun _ => hold
  · -- no loader is the matrix unit's
    exfalso
    have hf := (put_place F1.line (ev_lt F1.issue) (past_of F1.issue) F1.step).1
    have e1 : i2 = i0 := by have := F1.ev; rw [hr] at this; cases this; rfl
    subst e1
    have := F1.issue
    rw [h0] at this; cases this
    split at hf <;> omega
  have hT := T.issue
  have e1 : i2 = i0 := by have := T.ev; rw [hr] at this; cases this; rfl
  subst e1
  rw [h0] at hT; cases hT
  have hg : g = begins W t.1 n + q := by have := T.step; omega
  subst hg
  exact ⟨j1, t, i, δ, _, b1, a, hj1, r1, T, by have h1 := T.who.2.1; unfold rk at h1; rw [hc]; unfold ld; omega, T0, hold⟩

/-- **A matrix unit's read in a step and the copy that it reads from.** -/
theorem step_fill (F : Finished W) (TA : ToldAll W) (S : W.Step r c n q own second b s e h) {j o p : Nat} (hj : 3 ≤ j ∧ j ≤ 6) (h1 : stOff j ((begins W (ld c) n + q) % 6) ≤ o) (h2 : o < stOff j ((begins W (ld c) n + q) % 6) + stLen j) (hp : (W.H.fp r)[p]? = some (sm k c o)) :
    ∃ (w : W.E) (t : Thread k) (i : Nat) (i0 : W.E) (a : Access Loc W.E .unit), W.H.rf w (sm k c o) r ∧ W.H.obj r = false ∧ Fills W c j (begins W (ld c) n + q) w t i i0 a ∧ W.InStage (ld c) (begins W (ld c) n + q) j o ∧ begins W (ld c) n = begins W c n ∧ q < lenAt W c n := by
  have TN := F.totals.toSums
  have hin := List.mem_of_getElem? hp
  have hq := S.step
  have hb1 := stOff_eq hj ((begins W (ld c) n + q) % 6)
  have hg6 : (begins W (ld c) n + q) % 6 < 6 := Nat.mod_lt _ (by decide)
  have ho : 47104 ≤ o ∧ o < 228352 := by
    obtain ⟨a1, a2, a3, -⟩ := hb1
    have := Nat.mul_le_mul_left (stLen j) (show (begins W (ld c) n + q) % 6 + 1 ≤ 6 by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm _ 6] at this; omega
  obtain ⟨j1, t, i, δ, i0, b1, a, hj1, r1, T, hld, T0, hold⟩ := step_take F TA S ho hin
  have hrd := (take_mem T).1
  obtain ⟨w, hrf⟩ := W.ha.wf.rf_total r _ hrd hin
  obtain ⟨hww, -, hlw, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  rw [hld] at h1 h2 hb1 hg6 ⊢
  -- which of the stage's parts
  obtain ⟨a1, a2⟩ := in_stage W hj1 r1
  obtain ⟨rfl, -⟩ := one_stage hj hj1 hg6 hg6 le_rfl le_rfl h1 h2 a1 a2
  obtain ⟨z, u, iu, i1, b2, Z, hz, hbc⟩ := take_covered TN TA T hj r1
  have hzw := (fill_mem Z).1
  have px := take_px T hin
  have hne : z ≠ r := by rintro rfl; exact (take_mem T).2.1 hzw
  have hcz : W.H.Cause z r := (fill_px Z hz).cause px hne hbc
  -- the round, as both blocks count it
  have hk0 : kindOf own second ≠ 0 := by unfold kindOf; cases own <;> cases second <;> decide
  have hlen : lenAt W t.1 n = wideOf second / 128 := by
    obtain ⟨u, iu, b1, b2, b3, b4, b5, b6, L, tm, b7, b8, b9⟩ := id T0.1
    have := List.getElem?_eq_getElem (l := L) (i := 7) (by rw [row_len b7]; decide)
    have p7 : W.Posted t.1 n 7 _ := ⟨u, iu, b1, b2, b3, b4, b5, b6, L, _, b7, this, rfl⟩
    have h7 := posted_kind T0.1 p7
    have e7 := len_is p7 (by omega)
    cases own <;> cases second <;> simp only [kindOf, wideOf, Bool.false_eq_true, ite_true, ite_false] at h7 ⊢ <;> omega
  have up : ∀ c m, begins W c (m + 1) = begins W c m + lenAt W c m := fun _ _ => rfl
  have ht : turnOf W t.1 (begins W t.1 n + q) = n := round_is (len_pos W t.1) (Nat.le_add_right _ _) (show _ < begins W t.1 (n + 1) by rw [up]; omega)
  have ld1 : ld t.1 = ld c := T.who.2.2
  have t1 := take_told T
  have t2 := fill_told Z
  obtain ⟨e2, -, -⟩ := turn_pair TN ld1 t1 t2 (round_in (len_pos W t.1) _).2 (round_in (len_pos W c) _).2
  rw [ht] at t1 e2
  rw [← e2] at t2
  have e3 := begins_pair TN ld1 t1 t2 (m := n) (by omega) (by omega)
  have e4 := begins_pair TN ld1 t1 t2 (m := n + 1) le_rfl le_rfl
  rw [up, up] at e4
  suffices h : ∃ (t' : Thread k) (i' : Nat) (i0 : W.E) (a : Access Loc W.E .unit), Fills W c j (begins W t.1 n + q) w t' i' i0 a from by
    obtain ⟨t', i', i0, a, F'⟩ := h
    exact ⟨w, t', i', i0, a, hrf, (take_mem T).2.2.1, F', r1, e3, by omega⟩
  by_cases hwz : w = z
  · subst hwz; exact ⟨_, _, _, _, Z⟩
  have hov : ¬W.H.co w z := fun hco => W.ha.no_read_overwritten hrf hzw hz (fun e => hwz e.symm) hne hcz hco
  have hwi : ¬W.H.IsInit w := fun h => hov (W.ha.wf.co_init _ _ h hzw ⟨_, hlw, hz⟩ hwz)
  obtain ⟨j', hj', ⟨t', i', i0', b', g', q1, F'⟩ | ⟨_, _, _, _, _, _, _, -, T'⟩⟩ := stage_use TN TA hlw hwi (.inr hww) ho.1 ho.2 fun ho' => first_old F hrf hold ho' hwi
  swap
  · exact absurd hww (take_mem T').2.1
  obtain ⟨rfl, hs⟩ := in_one hj hj' r1 q1
  rcases Nat.lt_trichotomy g' (begins W t.1 n + q) with h | rfl | h
  · exfalso
    have h3 := (fill_px F' hlw).cause (fill_px Z hz) hwz (fill_fill TN TA F' Z h hs.symm)
    rcases W.ha.wf.co_total _ _ hww hzw ⟨_, hlw, hz⟩ hwz with h5 | h5
    · exact hov h5
    · exact W.ha.cohCause _ _ (.inr (.inl h5)) h3
  · exact ⟨_, _, _, _, F'⟩
  · exfalso
    have hne' : r ≠ w := by rintro rfl; exact (take_mem T).2.1 hww
    exact W.ha.not_cause_rf hrf (px.cause (fill_px F' hlw) hne' (take_fill TN TA T F' h hs))
end
end World
end Lachesis.MegaMoeEightGpus
