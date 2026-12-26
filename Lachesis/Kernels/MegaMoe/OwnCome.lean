import Kernels.MegaMoe.OwnTurn

/-! # A lane that its warp chose has done its line, though none of what follows need have happened -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
namespace World
/-- At a warp's barrier that a lane is past, each mate has been. -/
theorem mate_came {t u : Thread k} (hm : Mate u t) {B i' : Nat} (hB : syncLs [B] = true) (hi : i' < (W.runs t).length) (hp : W.Past t (i' + 1)) (hpc : W.pc t i' = B) :
    ∃ ib < (W.runs u).length, W.Past u ib ∧ W.pc u ib = B ∧ Tog (W.st u) (W.st t) (W.ρ u) (W.ρ t) ib i' := by
  obtain ⟨hK, m, hl⟩ := syncLs_at hB (List.mem_singleton.2 hpc)
  have hr := List.getElem?_eq_getElem hi
  have hpt : W.Past t i' := hp.mono (Nat.le_succ i')
  have hd : W.Done t i' := hp i' (Nat.lt_succ_self i')
  obtain ⟨x, y, v0, v1, hrec⟩ := warp_rec hi hl (.inl (W.all_good hr (by rw [hl]; rfl) hd hpt))
  obtain ⟨q, hq⟩ := hd ((own_of hr).2 (by rw [hrec]; rfl) : ownAt W.runs t i' 1 0 = some _)
  obtain ⟨z, hz, hrf, a, ⟨i, k', s1, u1, ha, j, o, ins, hme⟩, hco⟩ := World.has_joined hq (congrArg Fin.val hm.1) hm.2
  have hit := ev_lt ha
  have hpu := past_of ha
  have hr' := List.getElem?_eq_getElem hit
  obtain ⟨m1, m2, -, -, -⟩ := meets_at hr' ⟨k', j, (own_of hr').1 hme⟩
  injection m2 with _ _ _ m2
  obtain ⟨p1, T⟩ := at_meet hm hit hi hpu hpt m1 (by rw [show line (W.pc t i') = _ from hl]; rfl) m2.symm
  exact ⟨i, hit, hpu, p1.trans hpc, T⟩

/-- **Past its warp's barrier `B` after an election at `K` a lane has a mate that has done line `p`.** -/
theorem chosen_at {t : Thread k} {K p B : Nat} {δ : Nat → Option Int} (ok : soleOk K p = true) (hs : straightOk K p = true) (hKp : K + 1 < p) (hpB : p < B) (tK : together K = true) (hB : syncLs [B] = true)
    (hs' : flat p B = true) (hKB : ∀ q < len, potOk δ [(K, 1), (B, -1)] q = true) {β : Int} (hx : δ B = some β) {i' : Nat} (hi : i' < (W.runs t).length) (hpt : W.Past t (i' + 1)) (hpc : W.pc t i' = B) (h0 : 0 < cnt (W.st t) K i') :
    ∃ (u : Thread k) (j : Nat), Mate u t ∧ W.pc u j = p ∧ j < (W.runs u).length ∧ W.Past u j ∧ W.Done u j ∧ ∀ K', together K' = true → K' < p ∨ B ≤ K' → cnt (W.st u) K' j = cnt (W.st t) K' i' := by
  have T := W.way t
  obtain ⟨x, c, -, m, -, hK, -, hne, -⟩ := sole_lines ok
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show cnt (W.st t) K i' ≠ 0 by omega)
  obtain ⟨u, u1, u2, u3⟩ := W.thread t.1.val (wp t) (led k d t) (W.set.cta t) (W.wp_lt t) (W.led_lt t)
  have hm : Mate u t := ⟨Fin.ext u1, u2⟩
  obtain ⟨ib, b1, hpu, b2, T1⟩ := mate_came hm hB hi hpt hpc
  have h4 : cnt (W.st u) K ib = n + 1 := (T1.cnt K tK).trans hn
  obtain ⟨jk', c1, c3, c4, c5⟩ := (W.way u).last_visit h4
  have c3 : W.pc u jk' = K := c3
  have h10 := (elect_led hK hne (show jk' < (W.runs u).length by omega) (hpu.mono (by omega)) c3).trans ((W.led_mate hm).trans u3.symm)
  have go := goes_on ok hs b1 (by rw [b2]; omega) c3 c1.le (W.clean (hpu.mono (by omega))) h10 hKp (p - K) le_rfl
  have hj : jk' + (p - K) < ib := by
    rcases Nat.lt_or_eq_of_le go.1 with h | h
    · exact h
    · have := go.2; rw [h, b2] at this; omega
  have hpj : W.pc u (jk' + (p - K)) = p := by rw [go.2]; omega
  generalize hJ : jk' + (p - K) = J at *
  have U := W.way u
  have str : ∀ m ≤ B - p, J + m ≤ ib ∧ W.pc u (J + m) = p + m := by
    intro m
    induction m with
    | zero => intro _; exact ⟨hj.le, hpj⟩
    | succ m ih =>
      intro hm'
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hlt : J + m < ib := by
        rcases Nat.lt_or_eq_of_le h1 with h | h
        · exact h
        · rw [h, b2] at h2; omega
      refine ⟨hlt, ?_⟩
      have h3 := List.all_eq_true.1 hs' m (List.mem_range.2 (by omega))
      rcases U.goes (i := J + m) (by omega) with h4 | ⟨h4, -⟩
      · exfalso
        have h5 := U.pc_lt (i := J + m + 1) (by omega)
        exact absurd h4 (by omega)
      · rw [show (W.st u (J + m)).pc = p + m from h2, of_decide_eq_true h3, List.mem_singleton] at h4
        exact h4
  have hBj := str (B - p) le_rfl
  have hib : J + (B - p) = ib := by
    have e1 : W.pc u (J + (B - p)) = B := by rw [hBj.2]; omega
    have hBl : B < len := by rw [← b2]; exact U.pc_lt b1
    have w1 := U.pot hKB (i := J + (B - p)) (by omega) (a := β) (by rw [show (W.st u _).pc = B from e1]; exact hBl) (by rw [show (W.st u _).pc = B from e1]; exact hx)
    have w2 := U.pot hKB (i := ib) b1.le (a := β) (by rw [show (W.st u _).pc = B from b2]; exact hBl) (by rw [show (W.st u _).pc = B from b2]; exact hx)
    have k1 := U.cnt_mono (K := K) (show jk' + 1 ≤ J + (B - p) by omega)
    have k2 := U.cnt_mono (K := K) hBj.1
    have k3 : cnt (W.st u) K (jk' + 1) = n + 1 := by simp only [cnt, show (W.st u jk').pc = K from c3, ite_true, c4]
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at w1 w2
    exact U.visit_eq e1 b2 (by omega)
  refine ⟨u, J, hm, hpj, by omega, hpu.mono hj.le, hpu _ hj, fun K' h1 h2 => ?_⟩
  rw [← T1.cnt K' h1, ← hib]
  exact (U.cnt_same (Nat.le_add_right ..) fun m m1 m2 hq => by
    have h3 : W.pc u m = p + (m - J) := by have := (str (m - J) (by omega)).2; rwa [show J + (m - J) = m by omega] at this
    have hq : W.pc u m = K' := hq
    omega)
end World
end Lachesis.MegaMoe
