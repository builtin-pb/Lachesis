import Kernels.MegaMoeEightGpus.OthersV
import Kernels.MegaMoeEightGpus.OthersO

/-! # The first warps' meeting of all blocks, and what block 0 does behind it -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread} {rc : Rec} {N : Nat → Nat}

namespace World
theorem mask0 (hw : wp t = 0) : (3 : Nat).testBit (2 * wp t + rk t) = true := by
  have := rk_lt t; exact (by decide : ∀ j < 2, (3 : Nat).testBit j = true) _ (by omega)
theorem no_zero_adds (hu : wp u = 0) (h0 : ln u = 0) : W.Shuns u [(1046, 1051)] := fun x hx => by
  rw [List.mem_singleton.1 hx]
  exact shun_br line1129.1 line1129.2 (fun i h1 h2 h3 => by
    have h5 : u.2.val = 0 := by unfold wp at hu; unfold ln at h0; omega
    simp only [Term.eval, op_mov, op_ne, (tid_num h1.le).1, h5]; decide) (by decide)
/-- Who meets at 1076 or 1086 is of block 0. -/
theorem at1159 (hi : i < (W.runs t).length) (h : W.pc t i = 1076 ∨ W.pc t i = 1086) : t.1.val = 0 := in_first hi (by omega)

/-- How often a lane of block 0's first warp that signals to a rank has been at line 1072, by line. -/
def _root_.Lachesis.MegaMoeEightGpus.x1072 : List (Nat × Nat × Int) := [(0, 124, 0), (148, 188, 0), (277, 283, 0), (284, 860, 0), (875, 1073, 0), (1073, 1088, 1), (6486, 6487, 1), (6487, 6492, 0)]
theorem _root_.Lachesis.MegaMoeEightGpus.t1072 : tabX 3 (blkWays 0) d1141 [(1054, 1)] = true ∧ tabX 3 [(1055, 6486), (1065, 1073)] x1072 [(1072, 1)] = true ∧ behindOk 3 d1141 x1072 = true := by decide +kernel
theorem shun1072 (hc : t.1.val = 0) (h8 : t.2.val < 8) : W.Shuns t [(1055, 6486), (1065, 1073)] := fun x hx => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ways0 hc _ (by simp [blkWays])
  · obtain ⟨-, -, w1, w2, -⟩ := sig_who
    exact shun_br w1 w2 (fun i h1 h2 h3 => by
      simp only [tidOver, Term.eval, op_gt, op_mov, (tid_num h1.le).1]
      exact ite_eq_right (by omega)) (by decide)

variable (S : W.Stuck) (T : ∀ {t : Thread k} {i : Nat}, W.pc t i ∈ taskLs → ¬W.Rests t i)
include S T

theorem not_day (h : W.pc t i ∈ 119 :: 146 :: 278 :: dLs) : ¬W.Rests t i := fun hr => by
  by_cases h1 : W.pc t i = 851
  · exact no_867 S T h1 hr
  by_cases h2 : W.pc t i = 981
  · exact no_fore S (by simp [h2]) hr
  · exact not_pull S T (by simp only [dLs, List.mem_cons] at h ⊢; tauto) hr

/-- How a thread that stands for good behind these waits has passed line 1044. -/
theorem ahead1127 (hw : wp t < 4) (hs : W.Stands t i) : 0 < cnt (W.st t) 1044 i ∨ W.pc t i = 1044 ∧ cnt (W.st t) 1044 i = 0 := by
  obtain ⟨a0, a1, a2⟩ := a1127
  rcases (by omega : t.1.val = 0 ∨ 1 ≤ t.1.val ∧ t.1.val ≤ 48 ∨ 49 ≤ t.1.val) with hc | hc | hc
  · exact stand_ahead a0 (mask_low hw) (ways0 hc) hs fun hr h => not_day S T h hr
  · exact stand_ahead a1 (mask_low hw) (ways1 hc) hs fun hr h => not_day S T h hr
  · exact stand_ahead a2 (mask_low hw) (ways2 hc) hs fun hr h => not_day S T h hr
theorem come_1127 (hw : wp t < 4) : W.Comes t 1044 0 :=
  all_come S.toStopped (P := fun t => wp t < 4) (fun h h' => h.2 ▸ h') (togV 1044 (by simp)).1 (togV 1044 (by simp)).2 (fun hw hs => ahead1127 S T hw hs) (by decide) t hw
omit S T in
/-- The phase of barrier 0 at a line that all blocks come to. -/
theorem day_lap {p x : Nat} (hp : tab b0a p = some ((x : Nat) : Int) ∧ tab b0b p = some ((x + 1 : Nat) : Int) ∧ tab b0c p = some ((x : Nat) : Int)) (hw : wp t < 4) (hi : i < (W.runs t).length) (hq : W.Past t i) (h : W.pc t i = p) (hlp : p < 6503 := by decide) :
    cntL (barLs 0) (W.st t) i = if 1 ≤ t.1.val ∧ t.1.val ≤ 48 then x + 1 else x := by
  rcases (by omega : t.1.val = 0 ∨ 1 ≤ t.1.val ∧ t.1.val ≤ 48 ∨ 49 ≤ t.1.val) with hc | hc | hc
  · rw [ite_eq_right (by omega)]; exact lapX (b := 0) t0.1 (by decide) (mask_low hw) (ways0 hc) hi hq (by rw [h]; exact hp.1) (by rw [h]; exact hlp)
  · rw [ite_eq_left hc]; exact lapX (b := 0) t0.2.1 (by decide) (mask_low hw) (ways1 hc) hi hq (by rw [h]; exact hp.2.1) (by rw [h]; exact hlp)
  · rw [ite_eq_right (by omega)]; exact lapX (b := 0) t0.2.2 (by decide) (mask_low hw) (ways2 hc) hi hq (by rw [h]; exact hp.2.2) (by rw [h]; exact hlp)
theorem no_1127 (hpc : W.pc t i = 1044) : ¬W.Rests t i :=
  no_day_bar S (x := id) (by simp) hpc (fun u _ hw => come_1127 S T hw) fun {u i} hu hw h1 h2 h3 => by rw [day_lap (x := 2) (by decide) hw h1 h2 h3, hu]

/-- Each block has added to the first word. -/
theorem all_add0 (c : Nat) (hc : c < 148) : ∃ a ∈ W.adds 0, (W.H.ctaOf a).2 = c := by
  have hg : (0, 1049) ∈ gates := by decide
  obtain ⟨u, h1, h2, h3⟩ := W.thread c 0 0 hc (by decide) (by decide)
  have b5 : behindOk 3 d1127 x1132 = true := by decide +kernel
  obtain ⟨b1, b2, b3, b4⟩ := t1132
  have HK : ∀ {v : Thread k} {i : Nat}, Mate u v → W.Stands v i → 1 ≤ cnt (W.st v) 1044 i := fun {v i} hm hs => by
    rcases ahead1127 S T (show wp v < 4 by rw [← hm.2, h2]; decide) hs with h | ⟨h, -⟩
    · exact h
    · exact absurd (hs.resolve_right fun h1 => by rw [h1.2.2] at h; cases h) (no_1127 S T h)
  have hX := no_zero_adds (W := W) h2 h3
  have hm := mask0 h2
  have hK := (togV 1044 (by simp)).1
  obtain ⟨i, g1, g2, g3⟩ : ∃ i < (W.runs u).length, W.Past u (i + 1) ∧ W.pc u i = 1049 := by
    rcases (by omega : u.1.val = 0 ∨ 1 ≤ u.1.val ∧ u.1.val ≤ 48 ∨ 49 ≤ u.1.val) with hc | hc | hc
    · exact doer S hm hX (ways0 hc) b2 b1 hK (by decide) b5 HK
    · exact doer S hm hX (ways1 hc) b3 b1 hK (by decide) b5 HK
    · exact doer S hm hX (ways2 hc) b4 b1 hK (by decide) b5 HK
  obtain ⟨x, pk, g4, -⟩ := gate_rec hg g1 (g2.mono (Nat.le_succ i)) g3
  obtain ⟨a, ha⟩ := there g1 (g2 i (Nat.lt_succ_self i)) g4
  exact ⟨a, (gate_adds hg).2 ⟨u, i, x, ha, g3, g1, g2.mono (Nat.le_succ i)⟩, (congrArg Prod.snd (cta_own ha)).trans h1⟩
theorem no_1135 (hpc : W.pc t i = 1050) : ¬W.Rests t i := no_meeting (o := 0) (p := 1049) (by decide) S (all_add0 S T) hpc

theorem not_eve (h : W.pc t i ∈ 119 :: 146 :: 278 :: 1044 :: 1050 :: dLs) : ¬W.Rests t i := fun hr => by
  simp only [List.mem_cons] at h
  rcases h with h | h | h | h | h | h
  · exact not_day S T (by simp [h]) hr
  · exact not_day S T (by simp [h]) hr
  · exact not_day S T (by simp [h]) hr
  · exact no_1127 S T h hr
  · exact no_1135 S T h hr
  · exact not_day S T (by simp [h]) hr
theorem come_1141 (hw : wp t < 4) : W.Comes t 1054 0 :=
  all_come S.toStopped (P := fun t => wp t < 4) (fun h h' => h.2 ▸ h') (togV 1054 (by simp)).1 (togV 1054 (by simp)).2 (fun {t i} hw hs => by
    obtain ⟨a0, a1, a2⟩ := a1141
    rcases (by omega : t.1.val = 0 ∨ 1 ≤ t.1.val ∧ t.1.val ≤ 48 ∨ 49 ≤ t.1.val) with hc | hc | hc
    · exact stand_ahead a0 (mask_low hw) (ways0 hc) hs fun hr h => not_eve S T h hr
    · exact stand_ahead a1 (mask_low hw) (ways1 hc) hs fun hr h => not_eve S T h hr
    · exact stand_ahead a2 (mask_low hw) (ways2 hc) hs fun hr h => not_eve S T h hr) (by decide) t hw
theorem no_1141 (hpc : W.pc t i = 1054) : ¬W.Rests t i :=
  no_day_bar S (x := id) (by simp) hpc (fun u _ hw => come_1141 S T hw) fun {u i} hu hw h1 h2 h3 => by rw [day_lap (x := 3) (by decide) hw h1 h2 h3, hu]

/-- **A kernel that has stopped has signalled to every rank that it leaves**: its first warp is past 1072. -/
theorem leave_all (d : Fin 8) : ∃ a, W.X.ranks.leave k.j W.me d a := by
  obtain ⟨u, u1, u2, u3⟩ := W.thread 0 0 d.val (by decide) (by decide) (by omega)
  have h8 : u.2.val = d := by unfold wp at u2; unfold ln at u3; omega
  obtain ⟨m1, m2, m3⟩ := t1072
  obtain ⟨i, g1, g2, g3⟩ := doer (K := 1054) (p := 1072) S (mask0 u2) (shun1072 u1 (by omega)) (ways0 u1) m1 m2 (togV 1054 (by simp)).1 (by decide) m3 fun {v i} hv hs => by
    rcases stand_ahead a1141.1 (mask_low (show wp v < 4 by rw [← hv.2, u2]; decide)) (ways0 (hv.1 ▸ u1)) hs (fun hr h => not_eve S T h hr) with h | ⟨h, -⟩
    · exact h
    · exact absurd (hs.resolve_right fun h1 => by rw [h1.2.2] at h; cases h) (no_1141 S T h)
  obtain ⟨-, -, _, hr⟩ := at1072 S.uses S.begins g1 (g2.mono (Nat.le_succ i)) g3
  obtain ⟨a, ha⟩ := there1 g1 g2 hr
  obtain ⟨h9, h10⟩ := leave_at S.uses S.begins ha g3
  exact ⟨a, by convert h10 using 2; exact h8.symm⟩

theorem come_1159 (hw : wp t < 4) (hc : t.1.val = 0) : W.Comes t 1076 0 :=
  all_come S.toStopped (P := fun t => wp t < 4 ∧ t.1.val = 0) (fun h h' => ⟨h.2 ▸ h'.1, h.1 ▸ h'.2⟩) (togV 1076 (by simp)).1 (togV 1076 (by simp)).2 (fun {t i} hw hs => stand_ahead a1159.1 (mask_low hw.1) (ways0 hw.2) hs fun hr h => by
    by_cases h1 : W.pc t i = 1054
    · exact no_1141 S T h1 hr
    · exact not_eve S T (by simp only [List.mem_cons] at h ⊢; tauto) hr) (by decide) t ⟨hw, hc⟩
theorem no_1159 (hpc : W.pc t i = 1076) : ¬W.Rests t i := fun h => by
  have hc := at1159 (Stands.lt (.inl h)) (.inl hpc)
  exact no_day_bar S (n := 4) (x := id) (by simp) hpc (fun u hu hw => come_1159 S T hw (hu ▸ hc)) (fun {u i} hu hw h1 h2 h3 => lapX (b := 0) t0.1 (by decide) (mask_low hw) (ways0 (hu ▸ hc)) h1 h2 (by rw [h3]; decide)) h

variable (Lv : ∀ s, ∃ a, W.X.ranks.leave k.j s W.me a)
include Lv
theorem come_1168 (hw : wp t < 4) (hc : t.1.val = 0) : W.Comes t 1086 0 :=
  all_come S.toStopped (P := fun t => wp t < 4 ∧ t.1.val = 0) (fun h h' => ⟨h.2 ▸ h'.1, h.1 ▸ h'.2⟩) (togV 1086 (by simp)).1 (togV 1086 (by simp)).2 (fun {t i} hw hs => stand_ahead a1159.2 (mask_low hw.1) (ways0 hw.2) hs fun hr h => by
    by_cases h1 : W.pc t i = 1054
    · exact no_1141 S T h1 hr
    by_cases h2 : W.pc t i = 1076
    · exact no_1159 S T h2 hr
    by_cases h3 : W.pc t i = 1082
    · exact no_1082 S Lv h3 hr
    · exact not_eve S T (by simp only [List.mem_cons] at h ⊢; tauto) hr) (by decide) t ⟨hw, hc⟩
theorem no_1168 (hpc : W.pc t i = 1086) : ¬W.Rests t i := fun h => by
  have hc := at1159 (Stands.lt (.inl h)) (.inr hpc)
  exact no_day_bar S (n := 5) (x := id) (by simp) hpc (fun u hu hw => come_1168 S T Lv hw (hu ▸ hc)) (fun {u i} hu hw h1 h2 h3 => lapX (b := 0) t0.1 (by decide) (mask_low hw) (ways0 (hu ▸ hc)) h1 h2 (by rw [h3]; decide)) h
end World
end Lachesis.MegaMoeEightGpus
