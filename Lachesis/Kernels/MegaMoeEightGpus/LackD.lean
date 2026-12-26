import Kernels.MegaMoeEightGpus.LackC

/-! # What the steps' work brings to the barriers -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v : Thread k} {i j n g : Nat} {a : Access Loc Empty .thread}

namespace World
/-- A signal of a record that is done is there. -/
theorem signal_there {t : Thread k} {i n m : Nat} {rc : Rec} {l : List Loc} {u : Upd} {v : Val} {x : Ev Loc} (hr : (W.runs t)[i]? = some rc) (hd : W.Done t i) (hx : (rc.own[0]?).bind (·[n]?) = some x) (hb : (rc.unit[n]?).bind (·[m]?) = some (Access.signal l u v)) :
    ∃ a i0, W.H.ev i0 = .own t (t, i) 0 x ∧ W.H.ev a = .unit i0 (Access.signal l u v) := by
  obtain ⟨e, he⟩ := hd ((own_of hr).2 hx)
  obtain ⟨a, i0, b, h1, h2, name', h3⟩ := W.X.units he hr hb ((own_of hr).2 hx)
  refine ⟨a, i0, h2, ?_⟩
  obtain ⟨fp, op⟩ := b
  injection h3 with h4 h5
  simp only at h4 h5
  subst h4
  cases op <;> simp [Access.signal, Op.mapR] at h5
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h5
  exact h1

/-- **A line of a full stage's work, done, has brought its part.** -/
theorem full_arr (S : W.Stuck) {u : Thread k} {i j g c : Nat} (hi : i < (W.runs u).length) (hp : W.Past u (i + 1)) (hx : (W.pc u i, j) ∈ fullL) (hg : stp W u i = g + 1) (hc : c = if j = 2 then ld u.1 else u.1.val) :
    ∃ a, (stageP W).arr ⟨true, c, g % 6⟩ (g / 6) (if c % 2 = 0 ∨ j < 2 then j else j - 1) a := by
  have hd : W.Done u i := hp i (Nat.lt_succ_self i)
  have hpi := hp.mono (Nat.le_succ i)
  obtain ⟨-, -, -, hrk⟩ := full_role hx hi hpi rfl
  have hr := List.getElem?_eq_getElem hi
  have hv := done_step S.toStopped hi hd
  have go : ∀ {a i0 : W.E}, Hit W u i c (229472 + 8 * (g % 6)) (updOf W u.1 g j) a i0 → ∃ a, (stageP W).arr ⟨true, c, g % 6⟩ (g / 6) (if c % 2 = 0 ∨ j < 2 then j else j - 1) a := fun {a i0} h => by
    refine ⟨a, arr_full.2 ⟨by omega, u, i, j, i0, hpi, hi, hx, by omega, ⟨?_, rfl⟩, ?_⟩⟩
    · split
      · rename_i hj; rw [ite_eq_left hj] at hc; exact ⟨hrk hj, hc⟩
      · rename_i hj; rw [ite_eq_right hj] at hc; exact hc.symm
    · rw [show 6 * (g / 6) + g % 6 = g by omega]
      have : updOf W c g j = updOf W u.1 g j := by
        split at hc
        · rename_i hj; subst hj; rfl
        · rw [hc]
      rw [this]; exact h
  rcases full_rec S.tot.toSums hx hi hpi rfl hg hr hv with ⟨sem, v, ⟨-, hsem⟩, hrc⟩ | ⟨hj, a1, a2, rest, v, hrc, -⟩
  · rw [← hc] at hrc
    obtain ⟨a, ha⟩ := hd ((own_of hr).2 (by rw [hrc]; rfl) : ownAt W.X.all u i 0 0 = some _)
    refine go (a := a) (i0 := a) ⟨⟨0, _, ha⟩, .inl ⟨rfl, _, _, _, ha, ?_, .inr rfl⟩⟩
    rw [hsem]; unfold semA; split <;> exact ⟨_, _, rfl⟩
  · rw [ite_eq_right (by omega)] at hc
    obtain ⟨a, i0, h1, h2⟩ := signal_there (n := 0) (m := 2) (x := .issue .bulkMb) (l := mb k c (229472 + 8 * (g % 6))) (u := updOf W u.1 g j) (v := v) hr hd (by rw [hrc]; rfl) (by rw [hrc, hc]; rfl)
    exact go ⟨⟨0, _, h1⟩, .inr ⟨v, h2⟩⟩

/-- **A line that empties a stage, done, has brought its part.** -/
theorem empty_arr (S : W.Stuck) {u : Thread k} {i j g c : Nat} (hi : i < (W.runs u).length) (hp : W.Past u (i + 1)) (hx : (W.pc u i, j) ∈ emptyL) (hg : stp W u i = g + 1) (hc : if j = 0 then ld u.1 = ld c else u.1.val = c) :
    ∃ a, (stageP W).arr ⟨false, c, g % 6⟩ (g / 6) j a := by
  have hd : W.Done u i := hp i (Nat.lt_succ_self i)
  have hpi := hp.mono (Nat.le_succ i)
  obtain ⟨-, hpl, -, hrk, hkind⟩ := empty_role hx hi hpi rfl
  have hr := List.getElem?_eq_getElem hi
  have hv := done_step S.toStopped hi hd
  have hst : (stp W u i + 5) % 6 = g % 6 := by omega
  have go : ∀ {a i0 : W.E}, Hit W u i c (229520 + 8 * (g % 6)) (.mb 1 0) a i0 → ∃ a, (stageP W).arr ⟨false, c, g % 6⟩ (g / 6) j a := fun {a i0} h => by
    refine ⟨a, arr_empty.2 ⟨by omega, u, i, j, i0, hpi, hi, hx, by omega, ⟨?_, rfl⟩, h⟩⟩
    split <;> rename_i hj <;> simp only [hj, ite_true, ite_false] at hc hrk
    · exact ⟨hrk, hc⟩
    · rcases hkind with ⟨h, -⟩ | ⟨rfl, -⟩
      · exact absurd h hj
      · exact ⟨hrk, hc⟩
  rcases hkind with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · obtain ⟨-, a0, h3, h4⟩ := place_at hpl hi hpi rfl
    rw [hst] at h4
    simp only [Bool.false_eq_true, ite_false] at h4
    obtain ⟨u0, u1, hrc⟩ := signals (p := W.pc u i) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) hi hpi rfl hr hv h3 h4 (by unfold smBytes; omega) (by omega)
    simp only [ite_true] at hc
    rcases (show c = ld u.1 + 0 ∨ c = ld u.1 + 1 by unfold ld at hc ⊢; omega) with h | h
    · obtain ⟨a, i0, h1, h2⟩ := signal_there (n := 0) (m := 0) (x := .issue .commit) (l := mb k c (229520 + 8 * (g % 6))) (u := .mb 1 0) (v := u0) hr hd (by rw [hrc]; rfl) (by rw [hrc, h]; rfl)
      exact go ⟨⟨0, _, h1⟩, .inr ⟨_, h2⟩⟩
    · obtain ⟨a, i0, h1, h2⟩ := signal_there (n := 1) (m := 0) (x := .issue .commit) (l := mb k c (229520 + 8 * (g % 6))) (u := .mb 1 0) (v := u1) hr hd (by rw [hrc]; rfl) (by rw [hrc, h]; rfl)
      exact go ⟨⟨0, _, h1⟩, .inr ⟨_, h2⟩⟩
  · obtain ⟨sem, sp, y', a', tx, vt, v, h5, h6, h7, h8⟩ := stage_arr (List.mem_cons_of_mem _ hk) hi hpi rfl hr hv
    have h7 := h7 (fun h => by rw [h] at hx; revert hx; decide)
    subst h7
    rw [hst] at h8
    simp only [Bool.false_eq_true, ite_false] at h8
    simp only [show (1 : Nat) ≠ 0 by decide, ite_false] at hc
    rw [hc] at h8
    obtain ⟨a, ha⟩ := hd ((own_of hr).2 (by rw [h8]; rfl) : ownAt W.X.all u i 0 0 = some _)
    exact go (a := a) (i0 := a) ⟨⟨0, _, ha⟩, .inl ⟨rfl, _, _, _, ha, ⟨_, _, rfl⟩, .inr rfl⟩⟩

end World
end Lachesis.MegaMoeEightGpus
