import Kernels.TopK.D4

/-! # The third step: the prefix of the cluster's counts -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

/-- How many of the row's scores lie below bin `n`. -/
noncomputable def cs3 (k : KLaunch) (d : KDecoded) (ρ L n : Nat) : Nat := ((List.range n).map (tot k d ρ L)).sum
theorem cs3_zero {ρ L : Nat} : cs3 k d ρ L 0 = 0 := rfl
theorem cs3_succ {ρ L n : Nat} : cs3 k d ρ L (n + 1) = cs3 k d ρ L n + tot k d ρ L n := by unfold cs3; rw [List.range_succ, List.map_append, List.sum_append]; simp
theorem cs3_mono {ρ L a b : Nat} (h : a ≤ b) : cs3 k d ρ L a ≤ cs3 k d ρ L b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [cs3_succ]; omega

theorem cs3_hb {ρ L n : Nat} : cs3 k d ρ L n = ((List.range 8).map fun R => num (ln L R) fun p => kb k d ρ L R p < n).sum := by
  induction n with
  | zero => rw [cs3_zero]; simp [num, range8]
  | succ n ih =>
    rw [cs3_succ, ih, tot, ← List.sum_map_add]
    congr 1
    exact List.map_congr_left fun R _ => (num_add (fun p => by omega) fun p => by omega).symm
/-- All bins together hold the row. -/
theorem cs3_all {ρ L : Nat} (hL : 16384 < L) : cs3 k d ρ L 1024 = L := by
  have h1 (R : Nat) : num (ln L R) (fun p => kb k d ρ L R p < 1024) = ln L R := by
    unfold num; rw [List.filter_eq_self.2 fun p _ => by simpa using kb_lt]; simp
  rw [cs3_hb]
  simp only [h1, range8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have := fun r hr => ln_end (L := L) (r := r) hr hL
  have e0 := this 0 (by omega); have e1 := this 1 (by omega); have e2 := this 2 (by omega); have e3 := this 3 (by omega); have e4 := this 4 (by omega); have e5 := this 5 (by omega); have e6 := this 6 (by omega); have e7 := this 7 (by omega)
  have z := st_zero L; have w := st_end L
  have s1 := st_le (L := L) (r := 1) (by omega) hL; have s2 := st_le (L := L) (r := 2) (by omega) hL; have s3 := st_le (L := L) (r := 3) (by omega) hL; have s4 := st_le (L := L) (r := 4) (by omega) hL; have s5 := st_le (L := L) (r := 5) (by omega) hL; have s6 := st_le (L := L) (r := 6) (by omega) hL; have s7 := st_le (L := L) (r := 7) (by omega) hL
  simp only [Nat.reduceAdd] at e0 e1 e2 e3 e4 e5 e6 e7
  omega
theorem cs3_le {ρ L n : Nat} (hL : 16384 < L) (hn : n ≤ 1024) : cs3 k d ρ L n ≤ L := (cs3_mono hn).trans_eq (cs3_all hL)

/-- The bin at the margin: the first 2,048 end in it. -/
noncomputable def IsBin3 (k : KLaunch) (d : KDecoded) (ρ L b : Nat) : Prop := L - cs3 k d ρ L (b + 1) ≤ 2047 ∧ 2048 ≤ L - cs3 k d ρ L b
theorem bin3_exists {ρ L : Nat} (hL : 16384 < L) : ∃ b < 1024, IsBin3 k d ρ L b := by
  by_contra hn
  push Not at hn
  have : ∀ b ≤ 1024, 2048 ≤ L - cs3 k d ρ L b := by
    intro b
    induction b with
    | zero => intro _; rw [cs3_zero]; omega
    | succ b ih => intro hb; have h1 := ih (by omega); have h2 := hn b (by omega); unfold IsBin3 at h2; by_contra h3; exact h2 ⟨by omega, h1⟩
  have := this 1024 (Nat.le_refl _); rw [cs3_all hL] at this; omega
theorem bin3_unique {ρ L b b' : Nat} (h : IsBin3 k d ρ L b) (h' : IsBin3 k d ρ L b') : b = b' := by
  rcases Nat.lt_trichotomy b b' with hb | hb | hb
  · have := cs3_mono (k := k) (d := d) (ρ := ρ) (L := L) (show b + 1 ≤ b' from hb); have := h.1; have := h'.2; omega
  · exact hb
  · have := cs3_mono (k := k) (d := d) (ρ := ρ) (L := L) (show b' + 1 ≤ b from hb); have := h'.1; have := h.2; omega

/-- The sum of the bins of the last `δ` threads of the warp up to `q`. -/
noncomputable def ps3 (k : KLaunch) (d : KDecoded) (ρ L δ q : Nat) : Nat := cs3 k d ρ L (q + 1) - cs3 k d ρ L (max (q + 1 - δ) (32 * (q / 32)))
theorem ps3_step {ρ L δ w q : Nat} (hL : 16384 < L ∧ L ≤ 2 ^ 19) (hq : q < 32) (hw : w < 32) (hδ : 0 < δ) : (ps3 k d ρ L δ (32 * w + q) + if q < δ then 0 else ps3 k d ρ L δ (32 * w + (q - δ))) % 2 ^ 32 = ps3 k d ρ L (2 * δ) (32 * w + q) := by
  have h1 := cs3_le (k := k) (d := d) (ρ := ρ) (n := 32 * w + q + 1) hL.1 (by omega)
  unfold ps3
  rw [show (32 * w + q) / 32 = w by omega]
  split
  · rw [show max (32 * w + q + 1 - δ) (32 * w) = 32 * w by omega, show max (32 * w + q + 1 - 2 * δ) (32 * w) = 32 * w by omega]; omega
  · rw [show (32 * w + (q - δ)) / 32 = w by omega, show max (32 * w + q + 1 - δ) (32 * w) = 32 * w + q + 1 - δ by omega, show 32 * w + (q - δ) + 1 = 32 * w + q + 1 - δ by omega,
      show max (32 * w + q + 1 - δ - δ) (32 * w) = max (32 * w + q + 1 - 2 * δ) (32 * w) by omega]
    have h2 := cs3_mono (k := k) (d := d) (ρ := ρ) (L := L) (show 32 * w + q + 1 - δ ≤ 32 * w + q + 1 by omega)
    have h3 := cs3_mono (k := k) (d := d) (ρ := ρ) (L := L) (show max (32 * w + q + 1 - 2 * δ) (32 * w) ≤ 32 * w + q + 1 - δ by omega)
    omega

omit [Behind] in
set_option maxRecDepth 100000 in
theorem T2123_next {t : Thread k} (F L s n g : Nat) : ((T2123 (t := t) F L s n g).next []).next [] = .act (.ld (.sp .shared) 4 1 (dis 32 (v1291 k t) 528)) fun a =>
    sc 3785 1 (t.2.val % 32) (v393 k t) (a.getD 0 0) fun x1 => sc 3789 2 (t.2.val % 32) (v398 k t) x1 fun x2 => sc 3793 4 (t.2.val % 32) (v403 k t) x2 fun x3 => sc 3797 8 (t.2.val % 32) (v408 k t) x3 fun x4 => sc 3801 16 (t.2.val % 32) (v413 k t) x4 fun x5 =>
    br (v416 k t) (.act (.st (.sp .shared) 4 (dis 32 (v418 k t) 400) [x5]) fun _ => T2153 (t := t) F L s n g (a.getD 0 0) x5) (T2153 (t := t) F L s n g (a.getD 0 0) x5) := by
  unfold T2123 T2083; rfl
end Lachesis.TopK
#print axioms Lachesis.TopK.cs3_all
