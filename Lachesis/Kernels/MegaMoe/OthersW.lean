import Kernels.MegaMoe.OthersV
import Kernels.MegaMoe.OthersO

/-! # The first warps' meeting of all blocks, and what block 0 does behind it -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread} {rc : Rec} {N : Nat → Nat}

namespace World
theorem no_zero_adds (hu : wp u = 0) (h0 : ln u = 0) : W.Shuns u [(1129, 1138)] := fun x hx => by
  rw [List.mem_singleton.1 hx]
  exact shun_br line1129.1 line1129.2 (fun i h1 h2 h3 => by
    have h5 : u.2.val = 0 := by unfold wp at hu; unfold ln at h0; omega
    simp only [Term.eval, op_mov, op_ne, (tid_num h1.le).1, h5]; decide) (by decide)
/-- Who stands behind line 1143 and before 1170 is of block 0. -/
theorem at1159 (hi : i < (W.runs t).length) (h : W.pc t i = 1159 ∨ W.pc t i = 1168) : t.1.val = 0 := by
  have T := W.way t
  have h2 : domOk 1142 [(1143, 1170)] = true := by decide +kernel
  obtain ⟨j, hj, h3, h4⟩ := T.since_dom h2 hi.le (by rcases h with h | h <;> rw [show (W.st t i).pc = _ from h] <;> decide) (T.pc_lt hi)
  have h5 := h4 (j + 1) (Nat.lt_succ_self j) hj
  have h6 := (took_br (W := W) (t := t) (j := j) (by omega) h3 line1142.1 line1142.2).1
  by_contra hc
  have h7 : W.pc t (j + 1) ≠ 5923 := fun h => by rw [show (W.st t (j + 1)).pc = 5923 from h] at h5; revert h5; decide
  have h8 := (took_br (W := W) (t := t) (j := j) (by omega) h3 line1142.1 line1142.2).2 h7
  simp only [Term.eval, op_mov, op_ne, blk_num (show j ≤ (W.runs t).length by omega)] at h8
  have := W.set.cta t
  rw [ite_eq_left (by omega)] at h8; cases h8

variable (S : W.Stopped) (T : ∀ {t : Thread k} {i : Nat}, W.pc t i ∈ taskLs → ¬W.Rests t i)
include S T

theorem not_day (h : W.pc t i ∈ 119 :: 146 :: 241 :: dLs) : ¬W.Rests t i := fun hr => by
  by_cases h1 : W.pc t i = 867
  · exact no_867 S T h1 hr
  by_cases h2 : W.pc t i = 1020
  · exact no_1020 S T h2 hr
  · exact not_pull S T (by simp only [dLs, List.mem_cons] at h ⊢; tauto) hr

/-- How a thread that stands for good behind these waits has passed line 1127. -/
theorem ahead1127 (hw : wp t < 4) (hs : W.Stands t i) : 0 < cnt (W.st t) 1127 i ∨ W.pc t i = 1127 ∧ cnt (W.st t) 1127 i = 0 := by
  obtain ⟨a0, a1, a2⟩ := a1127
  rcases (by omega : t.1.val = 0 ∨ 1 ≤ t.1.val ∧ t.1.val ≤ 16 ∨ 17 ≤ t.1.val) with hc | hc | hc
  · exact stand_ahead a0 (mask_low hw) (ways0 hc) hs fun hr h => not_day S T h hr
  · exact stand_ahead a1 (mask_low hw) (ways1 hc) hs fun hr h => not_day S T h hr
  · exact stand_ahead a2 (mask_low hw) (ways2 hc) hs fun hr h => not_day S T h hr
theorem come_1127 (hw : wp t < 4) : W.Comes t 1127 0 :=
  all_come S told_all_right (P := fun t => wp t < 4) (fun h h' => h.2 ▸ h') (togV 1127 (by simp)).1 (togV 1127 (by simp)).2 (fun hw hs => ahead1127 S T hw hs) (by decide) t hw
omit S T in
/-- The phase of barrier 0 at a line that all blocks come to. -/
theorem day_lap {p x : Nat} (hp : tab b0a p = some ((x : Nat) : Int) ∧ tab b0b p = some ((x + 1 : Nat) : Int) ∧ tab b0c p = some ((x : Nat) : Int)) (hw : wp t < 4) (hi : i < (W.runs t).length) (hq : W.Past t i) (h : W.pc t i = p) :
    cntL (barLs 0) (W.st t) i = if 1 ≤ t.1.val ∧ t.1.val ≤ 16 then x + 1 else x := by
  rcases (by omega : t.1.val = 0 ∨ 1 ≤ t.1.val ∧ t.1.val ≤ 16 ∨ 17 ≤ t.1.val) with hc | hc | hc
  · rw [ite_eq_right (by omega)]; exact lapX (b := 0) t0.1 (by decide) (mask_low hw) (ways0 hc) hi hq (by rw [h]; exact hp.1)
  · rw [ite_eq_left hc]; exact lapX (b := 0) t0.2.1 (by decide) (mask_low hw) (ways1 hc) hi hq (by rw [h]; exact hp.2.1)
  · rw [ite_eq_right (by omega)]; exact lapX (b := 0) t0.2.2 (by decide) (mask_low hw) (ways2 hc) hi hq (by rw [h]; exact hp.2.2)
theorem no_1127 (hpc : W.pc t i = 1127) : ¬W.Rests t i :=
  no_day_bar S (x := id) (by simp) hpc (fun u _ hw => come_1127 S T hw) fun {u i} hu hw h1 h2 h3 => by rw [day_lap (x := 2) (by decide) hw h1 h2 h3, hu]

/-- Each block has added to the first word. -/
theorem all_add0 (c : Nat) (hc : c < 148) : ∃ a ∈ W.adds 0, W.H.ctaOf a = c := by
  have hg : (0, 1132) ∈ gates := by decide
  obtain ⟨u, h1, h2, h3⟩ := W.thread c 0 0 hc (by decide) (by decide)
  have b5 : behindOk 3 d1127 x1132 = true := by decide +kernel
  obtain ⟨b1, b2, b3, b4⟩ := t1132
  have HK : ∀ {v : Thread k} {i : Nat}, Mate u v → W.Stands v i → 1 ≤ cnt (W.st v) 1127 i := fun {v i} hm hs => by
    rcases ahead1127 S T (show wp v < 4 by rw [← hm.2, h2]; decide) hs with h | ⟨h, -⟩
    · exact h
    · exact absurd (hs.resolve_right fun h1 => by rw [h1.2.2] at h; cases h) (no_1127 S T h)
  have hX := no_zero_adds (W := W) h2 h3
  have hm := mask0 h2
  have hK := (togV 1127 (by simp)).1
  obtain ⟨i, g1, g2, g3⟩ : ∃ i < (W.runs u).length, W.Past u (i + 1) ∧ W.pc u i = 1132 := by
    rcases (by omega : u.1.val = 0 ∨ 1 ≤ u.1.val ∧ u.1.val ≤ 16 ∨ 17 ≤ u.1.val) with hc | hc | hc
    · exact doer S told_all_right hm hX (ways0 hc) b2 b1 hK (by decide) b5 HK
    · exact doer S told_all_right hm hX (ways1 hc) b3 b1 hK (by decide) b5 HK
    · exact doer S told_all_right hm hX (ways2 hc) b4 b1 hK (by decide) b5 HK
  have hd : W.Done u i := g2 i (Nat.lt_succ_self i)
  obtain ⟨x, pk, g4, -⟩ := gate_rec hg g1 (g2.mono (Nat.le_succ i)) g3 (done_step g1 hd)
  obtain ⟨a, ha⟩ := hd ((own_of (List.getElem?_eq_getElem g1)).2 (by rw [g4]; rfl) : ownAt W.runs u i 0 0 = some (gateE k 0 u.1 x))
  obtain ⟨l0, hl0⟩ : ∃ l, l ∈ gl k (bufA k + 0) 4 := by
    obtain ⟨-, h⟩ := gl_at W (v := bufA k + 0) (w := 4) (by omega) (by omega)
    obtain ⟨l, hl, -⟩ := h 0 (by decide); exact ⟨l, List.mem_of_getElem? hl⟩
  exact ⟨a, (gate_adds hg).2 (gate_writer hg hl0 (by simp only [Exec.In, Exec.fp, ha, Ev.fp]; exact hl0) (by simp [Exec.Writes, Exec.acc?, ha, Op.writes, Op.mapR]) (not_init_own ha)), (cta_own ha).trans h1⟩
theorem no_1135 (hpc : W.pc t i = 1135 ∨ W.pc t i = 1137) : ¬W.Rests t i := no_meeting (o := 0) (p := 1132) (by decide) S (all_add0 S T) hpc

theorem not_eve (h : W.pc t i ∈ 119 :: 146 :: 241 :: 1127 :: 1135 :: 1137 :: dLs) : ¬W.Rests t i := fun hr => by
  simp only [List.mem_cons] at h
  rcases h with h | h | h | h | h | h | h
  · exact not_day S T (by simp [h]) hr
  · exact not_day S T (by simp [h]) hr
  · exact not_day S T (by simp [h]) hr
  · exact no_1127 S T h hr
  · exact no_1135 S T (.inl h) hr
  · exact no_1135 S T (.inr h) hr
  · exact not_day S T (by simp [h]) hr
theorem come_1141 (hw : wp t < 4) : W.Comes t 1141 0 :=
  all_come S told_all_right (P := fun t => wp t < 4) (fun h h' => h.2 ▸ h') (togV 1141 (by simp)).1 (togV 1141 (by simp)).2 (fun {t i} hw hs => by
    obtain ⟨a0, a1, a2⟩ := a1141
    rcases (by omega : t.1.val = 0 ∨ 1 ≤ t.1.val ∧ t.1.val ≤ 16 ∨ 17 ≤ t.1.val) with hc | hc | hc
    · exact stand_ahead a0 (mask_low hw) (ways0 hc) hs fun hr h => not_eve S T h hr
    · exact stand_ahead a1 (mask_low hw) (ways1 hc) hs fun hr h => not_eve S T h hr
    · exact stand_ahead a2 (mask_low hw) (ways2 hc) hs fun hr h => not_eve S T h hr) (by decide) t hw
theorem no_1141 (hpc : W.pc t i = 1141) : ¬W.Rests t i :=
  no_day_bar S (x := id) (by simp) hpc (fun u _ hw => come_1141 S T hw) fun {u i} hu hw h1 h2 h3 => by rw [day_lap (x := 3) (by decide) hw h1 h2 h3, hu]

theorem come_1159 (hw : wp t < 4) (hc : t.1.val = 0) : W.Comes t 1159 0 :=
  all_come S told_all_right (P := fun t => wp t < 4 ∧ t.1.val = 0) (fun h h' => ⟨h.2 ▸ h'.1, h.1 ▸ h'.2⟩) (togV 1159 (by simp)).1 (togV 1159 (by simp)).2 (fun {t i} hw hs => stand_ahead a1159.1 (mask_low hw.1) (ways0 hw.2) hs fun hr h => by
    by_cases h1 : W.pc t i = 1141
    · exact no_1141 S T h1 hr
    · exact not_eve S T (by simp only [List.mem_cons] at h ⊢; tauto) hr) (by decide) t ⟨hw, hc⟩
theorem no_1159 (hpc : W.pc t i = 1159) : ¬W.Rests t i := fun h => by
  have hc := at1159 (Stands.lt (.inl h)) (.inl hpc)
  exact no_day_bar S (n := 4) (x := id) (by simp) hpc (fun u hu hw => come_1159 S T hw (hu ▸ hc)) (fun {u i} hu hw h1 h2 h3 => lapX (b := 0) t0.1 (by decide) (mask_low hw) (ways0 (hu ▸ hc)) h1 h2 (by rw [h3]; decide)) h

theorem come_1168 (hw : wp t < 4) (hc : t.1.val = 0) : W.Comes t 1168 0 :=
  all_come S told_all_right (P := fun t => wp t < 4 ∧ t.1.val = 0) (fun h h' => ⟨h.2 ▸ h'.1, h.1 ▸ h'.2⟩) (togV 1168 (by simp)).1 (togV 1168 (by simp)).2 (fun {t i} hw hs => stand_ahead a1159.2 (mask_low hw.1) (ways0 hw.2) hs fun hr h => by
    by_cases h1 : W.pc t i = 1141
    · exact no_1141 S T h1 hr
    by_cases h2 : W.pc t i = 1159
    · exact no_1159 S T h2 hr
    by_cases h3 : W.pc t i = 1165
    · exact no_signal S h3 hr
    · exact not_eve S T (by simp only [List.mem_cons] at h ⊢; tauto) hr) (by decide) t ⟨hw, hc⟩
theorem no_1168 (hpc : W.pc t i = 1168) : ¬W.Rests t i := fun h => by
  have hc := at1159 (Stands.lt (.inl h)) (.inr hpc)
  exact no_day_bar S (n := 5) (x := id) (by simp) hpc (fun u hu hw => come_1168 S T hw (hu ▸ hc)) (fun {u i} hu hw h1 h2 h3 => lapX (b := 0) t0.1 (by decide) (mask_low hw) (ways0 (hu ▸ hc)) h1 h2 (by rw [h3]; decide)) h
end World
end Lachesis.MegaMoe
