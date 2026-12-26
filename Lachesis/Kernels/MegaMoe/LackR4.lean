import Kernels.MegaMoe.LackR3

/-! # What the steps' work brings to the barriers -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- A signal of a record that is done is there. -/
theorem signal_there {t : Thread k} {i n m : Nat} {rc : Rec} {l : List Loc} {u : Upd} {v : Val} {x : Ev Loc} (hr : (W.runs t)[i]? = some rc) (hd : W.Done t i) (hx : (rc.own[0]?).bind (·[n]?) = some x) (hb : (rc.unit[n]?).bind (·[m]?) = some (Access.signal l u v)) :
    ∃ a i0, W.H.ev i0 = .own t (t, i) 0 x ∧ W.H.ev a = .unit i0 (Access.signal l u v) := by
  obtain ⟨e, he⟩ := hd ((own_of hr).2 hx)
  obtain ⟨a, i0, b, h1, h2, name', h3⟩ := W.units he hr hb ((own_of hr).2 hx)
  refine ⟨a, i0, h2, ?_⟩
  obtain ⟨fp, op⟩ := b
  injection h3 with h4 h5
  simp only at h4 h5
  subst h4
  cases op <;> simp [Access.signal, Op.mapR] at h5
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h5
  exact h1

/-- **A line of a full stage's work, done, has brought its part.** -/
theorem full_arr {u : Thread k} {i j g c : Nat} (hi : i < (W.runs u).length) (hp : W.Past u (i + 1)) (hx : (W.pc u i, j) ∈ fullL) (hg : stp W u i = g + 1) (hc : c = if j = 2 then ld u.1 else u.1.val) :
    ∃ a, (stageP W).arr ⟨true, c, g % 5⟩ (g / 5) (if c % 2 = 0 ∨ j < 2 then j else j - 1) a := by
  have TN := told_all_right W
  have hd : W.Done u i := hp i (Nat.lt_succ_self i)
  have hpi := hp.mono (Nat.le_succ i)
  obtain ⟨-, -, -, hrk⟩ := full_role hx hi hpi rfl
  have hr := List.getElem?_eq_getElem hi
  have hv := valid_done TN hi hd
  have go : ∀ {a i0 : W.E}, Hit W u i c (205664 + 8 * (g % 5)) (updOf W u.1 g j) a i0 → ∃ a, (stageP W).arr ⟨true, c, g % 5⟩ (g / 5) (if c % 2 = 0 ∨ j < 2 then j else j - 1) a := fun {a i0} h => by
    refine ⟨a, arr_full.2 ⟨by omega, u, i, j, i0, hpi, hi, hx, by omega, ⟨?_, rfl⟩, ?_⟩⟩
    · split
      · rename_i hj; rw [ite_eq_left hj] at hc; exact ⟨hrk hj, hc⟩
      · rename_i hj; rw [ite_eq_right hj] at hc; exact hc.symm
    · rw [show 5 * (g / 5) + g % 5 = g by omega]
      have : updOf W c g j = updOf W u.1 g j := by
        split at hc
        · rename_i hj; subst hj; rfl
        · rw [hc]
      rw [this]; exact h
  rcases full_rec TN hx hi hpi rfl hg hr hv with ⟨sem, v, ⟨-, hsem⟩, hrc⟩ | ⟨hj, a1, a2, rest, v, hrc, -⟩
  · rw [← hc] at hrc
    obtain ⟨a, ha⟩ := hd ((own_of hr).2 (by rw [hrc]; rfl) : ownAt W.runs u i 0 0 = some _)
    refine go (a := a) (i0 := a) ⟨⟨0, _, ha⟩, .inl ⟨rfl, _, _, _, ha, ?_, .inr rfl⟩⟩
    rw [hsem]; unfold semA; split <;> exact ⟨_, _, rfl⟩
  · rw [ite_eq_right (by omega)] at hc
    obtain ⟨a, i0, h1, h2⟩ := signal_there (n := 0) (m := 2) (x := .issue .bulkMb) (l := mb c (205664 + 8 * (g % 5))) (u := updOf W u.1 g j) (v := v) hr hd (by rw [hrc]; rfl) (by rw [hrc, hc]; rfl)
    exact go ⟨⟨0, _, h1⟩, .inr ⟨v, h2⟩⟩

/-- **A line that empties a stage, done, has brought its part.** -/
theorem empty_arr {u : Thread k} {i j g c : Nat} (hi : i < (W.runs u).length) (hp : W.Past u (i + 1)) (hx : (W.pc u i, j) ∈ emptyL) (hg : stp W u i = g + 1) (hc : if j = 0 then ld u.1 = ld c else u.1.val = c) :
    ∃ a, (stageP W).arr ⟨false, c, g % 5⟩ (g / 5) j a := by
  have TN := told_all_right W
  have hd : W.Done u i := hp i (Nat.lt_succ_self i)
  have hpi := hp.mono (Nat.le_succ i)
  obtain ⟨-, hpl, -, hrk, hkind⟩ := empty_role hx hi hpi rfl
  have hr := List.getElem?_eq_getElem hi
  have hv := valid_done TN hi hd
  have hst : (stp W u i + 4) % 5 = g % 5 := by omega
  have go : ∀ {a i0 : W.E}, Hit W u i c (205704 + 8 * (g % 5)) (.mb 1 0) a i0 → ∃ a, (stageP W).arr ⟨false, c, g % 5⟩ (g / 5) j a := fun {a i0} h => by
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
    · obtain ⟨a, i0, h1, h2⟩ := signal_there (n := 0) (m := 0) (x := .issue .commit) (l := mb c (205704 + 8 * (g % 5))) (u := .mb 1 0) (v := u0) hr hd (by rw [hrc]; rfl) (by rw [hrc, h]; rfl)
      exact go ⟨⟨0, _, h1⟩, .inr ⟨_, h2⟩⟩
    · obtain ⟨a, i0, h1, h2⟩ := signal_there (n := 1) (m := 0) (x := .issue .commit) (l := mb c (205704 + 8 * (g % 5))) (u := .mb 1 0) (v := u1) hr hd (by rw [hrc]; rfl) (by rw [hrc, h]; rfl)
      exact go ⟨⟨0, _, h1⟩, .inr ⟨_, h2⟩⟩
  · obtain ⟨sem, sp, y', a', tx, vt, v, h5, h6, h7, h8⟩ := stage_arr (List.mem_cons_of_mem _ hk) hi hpi rfl hr hv
    have h7 := h7 (fun h => by rw [h] at hx; revert hx; decide)
    subst h7
    rw [hst] at h8
    simp only [Bool.false_eq_true, ite_false] at h8
    simp only [show (1 : Nat) ≠ 0 by decide, ite_false] at hc
    rw [hc] at h8
    obtain ⟨a, ha⟩ := hd ((own_of hr).2 (by rw [h8]; rfl) : ownAt W.runs u i 0 0 = some _)
    exact go (a := a) (i0 := a) ⟨⟨0, _, ha⟩, .inl ⟨rfl, _, _, _, ha, ⟨_, _, rfl⟩, .inr rfl⟩⟩

/-- The work of a step has a line for each part that its warp brings. -/
theorem _root_.Lachesis.MegaMoe.parts_all : (workL2.all fun (E, p, _) => (!(elLs 4 0).any (Nat.beq E) || [0, 3, 4].all fun j => (List.range (p - E + 1)).any fun m => fullL.any fun y => Nat.beq y.1 (E + m) && Nat.beq y.2 j) &&
    (!(elLs 5 0).any (Nat.beq E) || [1, 5, 6].all fun j => (List.range (p - E + 1)).any fun m => fullL.any fun y => Nat.beq y.1 (E + m) && Nat.beq y.2 j) &&
    (!(elLs 6 1).any (Nat.beq E) || ((List.range (p - E + 1)).any fun m => fullL.any fun y => Nat.beq y.1 (E + m) && Nat.beq y.2 2) && ((List.range (p - E + 1)).any fun m => emptyL.any fun y => Nat.beq y.1 (E + m) && Nat.beq y.2 1)) &&
    (!(elLs 6 0).any (Nat.beq E) || (List.range (p - E + 1)).any fun m => emptyL.any fun y => Nat.beq y.1 (E + m) && Nat.beq y.2 0)) = true := by decide +kernel
theorem _root_.Lachesis.MegaMoe.part_at {L : List (Nat × Nat)} {E n j : Nat} (h : ((List.range (n + 1)).any fun m => L.any fun y => Nat.beq y.1 (E + m) && Nat.beq y.2 j) = true) : ∃ m ≤ n, (E + m, j) ∈ L := by
  obtain ⟨m, h1, h2⟩ := List.any_eq_true.1 h
  obtain ⟨⟨a, b⟩, h3, h4⟩ := List.any_eq_true.1 h2
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h4
  obtain ⟨rfl, rfl⟩ := h4
  exact ⟨m, by have := List.mem_range.1 h1; omega, h3⟩

/-- All lanes of warp `w` of block `c` have passed the barrier of step `g`. -/
def Passed (W : World k d C) (c w g : Nat) : Prop := ∀ u : Thread k, u.1.val = c → wp u = w → ∃ F ≤ (W.runs u).length, W.Past u F ∧ g < cntL (baLs w (c % 2)) (W.st u) F

theorem Passed.done {c w g : Nat} (hc : c < 148) (hw : 4 ≤ w ∧ w ≤ 6) (h : Passed W c w g) :
    ∃ (u : Thread k) (i0 E p B : Nat), u.1.val = c ∧ wp u = w ∧ (E, p, B) ∈ workL2 ∧ (elLs w (c % 2)).any (Nat.beq E) = true ∧ ∀ m ≤ p - E, i0 + m < (W.runs u).length ∧ W.Past u (i0 + m + 1) ∧ W.pc u (i0 + m) = E + m ∧ stp W u (i0 + m) = g + 1 := by
  obtain ⟨t, h1, h2, -⟩ := W.thread c w 0 hc (by omega) (by decide)
  have hr : rk t = c % 2 := by unfold rk; rw [h1]
  obtain ⟨u, i0, E, p, B, hm, a1, a2, a3⟩ := step_done (t := t) (by omega) (g := g) fun u hm => by
    rw [h2, hr]; exact h u (by rw [← hm.1]; exact h1) (hm.2.symm.trans h2)
  rw [h2, hr] at a2
  exact ⟨u, i0, E, p, B, by rw [← hm.1]; exact h1, hm.2.symm.trans h2, a1, List.any_eq_true.2 ⟨E, a2, Nat.beq_refl E⟩, a3⟩

/-- **A stage is full once both loaders have passed the step**, and, in the pair's first block, the relay. -/
theorem stage_full {c g : Nat} (hc : c < 148) (h4 : Passed W c 4 g) (h5 : Passed W c 5 g) (h6 : c % 2 = 0 → Passed W (c + 1) 6 g) : (stageP W).Filled ⟨true, c, g % 5⟩ (g / 5) := by
  have key : ∀ j < 7, (j = 2 → c % 2 = 0) → ∃ a, (stageP W).arr ⟨true, c, g % 5⟩ (g / 5) (if c % 2 = 0 ∨ j < 2 then j else j - 1) a := fun j hj h2 => by
    by_cases hj2 : j = 2
    · subst hj2
      have h2 := h2 rfl
      obtain ⟨u, i0, E, p, B, a1, a2, a3, a4, a5⟩ := (h6 h2).done (by omega) (by omega)
      have h := List.all_eq_true.1 parts_all _ a3
      simp only [show (c + 1) % 2 = 1 by omega] at a4
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', a4, Bool.true_eq_false, false_or] at h
      obtain ⟨m, m1, m2⟩ := part_at h.1.2.1
      obtain ⟨b1, b2, b3, b4⟩ := a5 m m1
      exact full_arr b1 b2 (by rw [b3]; exact m2) b4 (by simp only [ite_true]; unfold ld; omega)
    · have go : ∀ {w : Nat}, 4 ≤ w ∧ w ≤ 6 → Passed W c w g → (∀ E p B, (E, p, B) ∈ workL2 → (elLs w (c % 2)).any (Nat.beq E) = true → ((List.range (p - E + 1)).any fun m => fullL.any fun y => Nat.beq y.1 (E + m) && Nat.beq y.2 j) = true) → ∃ a, (stageP W).arr ⟨true, c, g % 5⟩ (g / 5) (if c % 2 = 0 ∨ j < 2 then j else j - 1) a := fun {w} hw hP H => by
        obtain ⟨u, i0, E, p, B, a1, a2, a3, a4, a5⟩ := hP.done hc hw
        obtain ⟨m, m1, m2⟩ := part_at (H E p B a3 a4)
        obtain ⟨b1, b2, b3, b4⟩ := a5 m m1
        exact full_arr b1 b2 (by rw [b3]; exact m2) b4 (by rw [ite_eq_right hj2]; exact a1.symm)
      by_cases h : j = 0 ∨ j = 3 ∨ j = 4
      · refine go (w := 4) (by decide) h4 fun E p B g1 g2 => ?_
        have h7 := List.all_eq_true.1 parts_all _ g1
        have g2 : (elLs 4 0).any (Nat.beq E) = true := g2
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', g2, Bool.true_eq_false, false_or, List.all_eq_true] at h7
        exact h7.1.1.1 j (by simp; omega)
      · refine go (w := 5) (by decide) h5 fun E p B g1 g2 => ?_
        have h7 := List.all_eq_true.1 parts_all _ g1
        have g2 : (elLs 5 0).any (Nat.beq E) = true := g2
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', g2, Bool.true_eq_false, false_or, List.all_eq_true] at h7
        exact h7.1.1.2 j (by simp; omega)
  intro p hp
  by_cases h2 : c % 2 = 0
  · have : p < 7 := by simpa [stageP, h2, Mode.slots] using hp
    obtain ⟨a, ha⟩ := key p this fun _ => h2
    rw [ite_eq_left (.inl h2)] at ha; exact ⟨a, ha⟩
  · have : p < 6 := by simpa [stageP, h2, Mode.slots] using hp
    by_cases hp2 : p < 2
    · obtain ⟨a, ha⟩ := key p (by omega) (by omega)
      rw [ite_eq_left (.inr hp2)] at ha; exact ⟨a, ha⟩
    · obtain ⟨a, ha⟩ := key (p + 1) (by omega) (by omega)
      rw [ite_eq_right (by omega)] at ha; exact ⟨a, ha⟩

/-- **A stage is empty once the matrix unit has passed the step**, and, in the pair's second block, the relay. -/
theorem stage_empty {c g : Nat} (hc : c < 148) (h0 : Passed W (ld c) 6 g) (h1 : c % 2 = 1 → Passed W c 6 g) : (stageP W).Filled ⟨false, c, g % 5⟩ (g / 5) := by
  have k0 : ∃ a, (stageP W).arr ⟨false, c, g % 5⟩ (g / 5) 0 a := by
    obtain ⟨u, i0, E, p, B, a1, a2, a3, a4, a5⟩ := h0.done (by unfold ld; omega) (by decide)
    have h := List.all_eq_true.1 parts_all _ a3
    simp only [show ld c % 2 = 0 by unfold ld; omega] at a4
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', a4, Bool.true_eq_false, false_or] at h
    obtain ⟨m, m1, m2⟩ := part_at h.2
    obtain ⟨b1, b2, b3, b4⟩ := a5 m m1
    exact empty_arr b1 b2 (by rw [b3]; exact m2) b4 (by simp only [ite_true]; rw [a1]; unfold ld; omega)
  intro p hp
  by_cases h2 : c % 2 = 0
  · obtain rfl : p = 0 := by simpa [stageP, h2, Mode.slots] using hp
    exact k0
  · have : p < 2 := by simpa [stageP, h2, Mode.slots] using hp
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
    · exact k0
    · obtain ⟨u, i0, E, p, B, a1, a2, a3, a4, a5⟩ := (h1 (by omega)).done hc (by decide)
      have h := List.all_eq_true.1 parts_all _ a3
      simp only [show c % 2 = 1 by omega] at a4
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', a4, Bool.true_eq_false, false_or] at h
      obtain ⟨m, m1, m2⟩ := part_at h.1.2.2
      obtain ⟨b1, b2, b3, b4⟩ := a5 m m1
      exact empty_arr b1 b2 (by rw [b3]; exact m2) b4 (by simpa using a1)
end World
end Lachesis.MegaMoe
