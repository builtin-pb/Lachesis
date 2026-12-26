import Kernels.MegaMoeEightGpus.DataRow
import Kernels.MegaMoeEightGpus.OwnFront
import Kernels.MegaMoeEightGpus.OwnFull

/-! # What a copy out of a warp's place reads was copied in in the same turn -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Num

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j q x c : Nat}

theorem row_from (TN : ToldAll W) (Fe : Fetched W) : RowFrom W := fun {t i e0 r w2 y u0 z} hpc he hr hz hrf => by
  have hi := ev_lt he
  have hp := past_of he
  have hw4 := pull_warp hi hp (by omega)
  obtain ⟨-, rfl, -⟩ := out_events TN hpc he
  have ce : W.H.tcgen05 e0 = false := by unfold Exec.tcgen05; rw [he]; rfl
  obtain ⟨v, iv, g1, g2, g3, g4, g5, g6⟩ := lone_done (K := 662) (p := 680) (B := 683) (by decide) he ce le_rfl (by rw [hpc]; decide) (by rw [hpc]; decide)
  -- the turn's copy in
  obtain ⟨_, _, _, _, _, _, _, _, hrec, _⟩ := in_rec TN g3 g4 g2 (done_valid TN g3 g5)
  obtain ⟨e1, he1⟩ := g5 ((own_of (List.getElem?_eq_getElem g3)).2 (by rw [hrec]; rfl) : ownAt W.X.all v iv 0 0 = some (.issue .bulkMb))
  obtain ⟨-, -, -, q, o, ld, r1, w, u1, u2, -, -, -, -, h5, -, h7, -⟩ := in_events TN g2 he1
  have hct : v.1.val = t.1.val := congrArg Fin.val g1.1
  have hwt : wp v = wp t := g1.2
  have hin : W.H.In w (sm k t.1 (rowAt (wp t) + z)) := by
    unfold Exec.In; rw [World.fp_unit h5]
    have := h7 (rowAt (wp v) + z) (by omega) (by omega)
    rw [hwt, hct] at this
    have e : k.byte (sm k t.1 (rowAt (wp t) + z)) = sm k t.1 (rowAt (wp t) + z) := by
      have := map_lone (k := k) (fp := [sm k t.1 (rowAt (wp t) + z)]) fun l hl => by rw [List.mem_singleton.1 hl]; infer_instance
      simpa using this
    exact List.mem_map.2 ⟨_, this, e⟩
  have hinr : W.H.In r (sm k t.1 (rowAt (wp t) + z)) := by
    unfold Exec.In; rw [World.fp_unit hr, smRun_fp]; exact List.mem_of_getElem? (smRun_get hz)
  have hrr : W.H.Reads r := by simp [Exec.Reads, Exec.acc?, hr, Op.reads]
  have hww : W.H.Writes w := by simp [Exec.Writes, Exec.acc?, h5, Op.writes]
  have ho : 1536 ≤ rowAt (wp t) + z ∧ rowAt (wp t) + z < 30720 := by unfold rowAt; omega
  have hoi := never_5803 (by omega) hi.le hp
  have hoiv := never_5803 (by omega : wp v < 8) g3.le g4
  have or' : Old W r := ⟨t, i, ⟨e0, _, _, he, .inr (by simp [Exec.issueOf, hr])⟩, hoi⟩
  have ow : Old W w := ⟨v, iv, ⟨e1, _, _, he1, .inr (by simp [Exec.issueOf, h5])⟩, hoiv⟩
  -- the uses of the place
  obtain ⟨wr, e0', t', i', b', V⟩ := row_use TN Fe or' (.inl hrr) hinr ho.1 ho.2
  obtain rfl := V.writes.2.1 hrr
  obtain ⟨-, y', hv⟩ := V.at_
  obtain ⟨rfl, rfl⟩ := of_unit V.mem.ev hv ⟨e0, _, _, he, .inr (by simp [Exec.issueOf, hr])⟩
  obtain ⟨wr, e1', v', iv', b1, X⟩ := row_use TN Fe ow (.inr hww) hin ho.1 ho.2
  obtain rfl := X.writes.1.1 hww
  obtain ⟨-, y1, hv1⟩ := X.at_
  obtain ⟨rfl, rfl⟩ := of_unit X.mem.ev hv1 ⟨e1, _, _, he1, .inr (by simp [Exec.issueOf, h5])⟩
  obtain ⟨hw2, -, hl2, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  have hxr : w ≠ r := by rintro rfl; rw [h5] at hr; cases hr
  have hcr : W.H.Cause w r := in_out TN X V hxr g6
  have hi2 : ¬W.H.IsInit w2 := fun h => W.ha.no_read_init hrf h hww hin (of_not_init ⟨e1, _, _, he1, .inr (by simp [Exec.issueOf, h5])⟩) hxr hcr
  -- what comes after the farewell comes after the read
  have o2 : Old W w2 := by
    obtain ⟨u, j, hof⟩ := of_any hi2 ⟨_, _, hl2⟩
    by_cases h0 : cnt (W.st u) 5803 j = 0
    · exact ⟨u, j, hof, h0⟩
    obtain ⟨wr, n, L⟩ := late_use TN Fe hof h0 (.inr hw2) hl2 (by omega)
    exact (W.ha.not_cause_rf hrf (old_late (row_early TN Fe ho.1 ho.2) or' (.inl hrr) hinr L (by rintro rfl; simp [Exec.Writes, Exec.acc?, hr, Op.writes] at hw2))).elim
  obtain ⟨wr, e2, t2, i2, b2, U⟩ := row_use TN Fe o2 (.inr hw2) hl2 ho.1 ho.2
  obtain rfl := U.writes.1.1 hw2
  have key : w2 = w := by
    by_contra hne
    rcases Nat.lt_trichotomy (trn W t2 i2) (trn W v iv) with h | h | h
    · exact W.ha.no_read_overwritten hrf hww hin (Ne.symm hne) hxr hcr (co_of (turn_order TN U X hne h) hw2 hww hl2 hin hne)
    · exact hne (row_in_one TN U X h)
    · exact W.ha.not_cause_rf hrf (turn_order TN V U (by rintro rfl; rw [g6] at h; exact absurd (V.writes.1.1 hw2) (by simp)) (g6 ▸ h))
  subst key
  exact ⟨v, iv, e1, _, ld, r1, g1, g2, g6, he1, h5⟩
end Lachesis.MegaMoeEightGpus
