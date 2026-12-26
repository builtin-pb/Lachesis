import Kernels.FA4Causal.Numbers

/-! # A row's scales, its sum and its maximum, from the lane that reckons them to the lane that uses them -/

namespace Lachesis.FA4Causal
open Front Flow Exec V

variable {k : KLaunch} {d : KDecoded} {q : Call} {runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

theorem take_mem {c w l t0 j us : Nat} {W : World} (hw : 8 ≤ w ∧ w < 12) (ht : t0 < W.T) (h1 : 1 ≤ j) (hj : j ≤ W.n k q c t0) (hu : us < 2) (top : Bool) (htop : top = true → j = W.n k q c t0) :
    (⟨t0 + 1, j, 50 * us + if top then 2 else 1, .ld fun l => wordAt top us (rowOf w l)⟩ : Entry) ∈ prog k q c W w l := by
  rcases Nat.lt_or_eq_of_le hj with hj | rfl
  · obtain rfl : top = false := by cases top <;> [rfl; exact absurd (htop rfl) (by omega)]
    refine in8 hw ht (.inl ⟨j, hj, fun m => ?_⟩)
    unfold part8; rw [ite_eq_right (by omega)]
    interval_cases us
    · refine List.mem_append_left _ ?_; unfold scale_; mm
    · refine List.mem_append_right _ ?_; unfold scale_; mm
  · interval_cases us
    · refine in8 hw ht (.inr (.inl ?_)); unfold layOut; cases top <;> mm
    · refine in8 hw ht (.inr (.inr (.inl ?_))); unfold layOut; cases top <;> mm

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q runs runs H P Q ts F' z) {t s g : Thread k}
include W

/-- **A row's word is handed on**: what the scaling lane loads is what the row's lane stored. -/
theorem word_on (hX : (k.prog d).Executes runs H) (hD : Done k d runs F' z) {t0 us r : Nat} (ht0 : t0 < (wld runs t).T) (hne : runs t ≠ []) (hu : us < 2) (hr : r < 128)
    (hs : s.1 = t.1) (hsw : wp s = 4 * us + r / 32) (hsl : ln s = r % 32) (hg : g.1 = t.1) (hgw : wp g = 8 + r / 32) (hgl : ln g = r % 32)
    {w0 w8 : Nat → Nat → Nat → List Nat} (hN : Named k q s (P s) (ts s) w0) (hN' : Named k q g (P g) (ts g) w8) {top : Bool} {j : Nat} (h1 : 1 ≤ j) (hj : j ≤ (wld runs t).n k q t.1 t0) (htop : top = true → j = (wld runs t).n k q t.1 t0) :
    ∃ v, w0 t0 j (if top then 1 else if j < (wld runs t).n k q t.1 t0 then 7 else 0) = [v] ∧ w8 t0 j (50 * us + if top then 2 else 1) = [v % 2 ^ 32] := by
  have e1 : wld runs s = wld runs t := wd_c (congrArg Fin.val hs)
  have e2 : wld runs g = wld runs t := wd_c (congrArg Fin.val hg)
  have r1 : rowOf (wp s) (ln s) = r := by unfold rowOf; omega
  have r2 : rowOf (wp g) (ln g) = r := by unfold rowOf; omega
  have u1 : wp s / 4 = us := by omega
  obtain ⟨i1, m1, rc1, s1, f1⟩ := W.fits hN (hD.over s (hD.all t s hs.symm hne)).1 (put_mem (k := k) (q := q) (c := s.1) (l := ln s) (top := top) (t0 := t0) (j := j) (by omega) (by rw [e1]; exact ht0) h1 (by rw [e1, hs]; exact hj) (by rw [e1, hs]; exact htop)) rfl
  obtain ⟨i2, m2, rc2, s2, f2⟩ := W.fits hN' (hD.over g (hD.all t g hg.symm hne)).1 (take_mem (k := k) (q := q) (c := g.1) (l := ln g) (t0 := t0) (j := j) (us := us) (by omega) (by rw [e2]; exact ht0) h1 (by rw [e2, hg]; exact hj) hu top (by rw [e2, hg]; exact htop)) rfl
  simp only [Nat.add_sub_cancel, e1, hs] at f1
  simp only [Nat.add_sub_cancel, e2, hg] at f2
  generalize hw1 : w0 t0 j (if top then 1 else if j < (wld runs t).n k q t.1 t0 then 7 else 0) = l1 at f1
  generalize hw2 : w8 t0 j (50 * us + if top then 2 else 1) = l2 at f2
  cases f1 with
  | @st o v =>
  cases f2 with
  | @ld o' v' u' hgv =>
  obtain ⟨a, ha⟩ := hX.own_event (t := s) (i := i1) (k := 0) (j := 0) (x := .acc ⟨by_ t.1 (wordAt top (wp s / 4) (rowOf (wp s) (ln s))) 4, .write .weak (v % 2 ^ 32)⟩) (by simp [ownAt, s1.rec_])
  obtain ⟨e, he⟩ := hX.own_event (t := g) (i := i2) (k := 0) (j := 0) (x := .acc ⟨by_ t.1 (wordAt top us (rowOf (wp g) (ln g))) 4, .read .weak .ret v'⟩) (by simp [ownAt, s2.rec_])
  rw [u1, r1] at ha; rw [r2] at he
  have Ta : ScaleT k q runs P ts F' H t.1 top us r (2 * ((world runs t.1).K k q t.1 t0 + t0 + j)) a :=
    .put ⟨_, rfl⟩ (congrArg Fin.val hs) (by omega) u1 r1 ht0 h1 hj htop (by simp only [Entry.place, e1, hs]) ⟨⟨_, s1⟩, ha⟩
  have Te : ScaleT k q runs P ts F' H t.1 top us r (2 * ((world runs t.1).K k q t.1 t0 + t0 + j) + 1) e :=
    .get (congrArg Fin.val hg) (by omega) hu r2 ht0 h1 hj htop rfl ⟨⟨_, s2⟩, he⟩
  obtain ⟨x, rfl, hx⟩ := W.word_read (c := t.1.val) (fun p hp => W.scale_turns (top := top) hu hr hp) (by omega) he Te ha Ta
  refine ⟨v, rfl, ?_⟩
  rw [hgv x rfl, hx, Nat.mod_mod]
end Play
end Lachesis.FA4Causal
