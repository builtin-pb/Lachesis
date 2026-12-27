import Kernels.GatedDelta.TruthRound

/-! # The output's copies stay in the output

Along what precedes what, every copy has read a whole map. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

namespace History
variable {H : History k d} {t L : Thread k} {n i j : Nat} {r : Rec}

theorem copy_lines {p : Nat} (h : p ∈ copyLines) : p = 7479 ∨ p = 7482 := by simpa [copyLines] using h

/-- Lines after a copy, up to the wait for it. -/
theorem after_copy {i j : Nat} (hp : (H.st t i).pc ∈ copyLines) (hij : i < j) (hj : j < (H.runs t).length) (hq : (H.st t j).pc < 7479) :
    ∀ m, (H.st t i).pc + m ≤ 7484 → i + m < j ∧ (H.st t (i + m)).pc = (H.st t i).pc + m
  | 0, _ => ⟨hij, rfl⟩
  | m + 1, h => by
    obtain ⟨h1, h2⟩ := after_copy hp hij hj hq m (by omega)
    have h0 : 7479 ≤ (H.st t i).pc := by rcases copy_lines hp with h | h <;> omega
    have T := H.st_tape t
    have hr := List.getElem?_eq_getElem (l := H.runs t) (i := i + m) (by omega)
    have hr' := List.getElem?_eq_getElem (l := H.runs t) (i := i + m + 1) (by omega)
    have pl : ∀ p, 7479 ≤ p → p < 7484 → plain (line p).2 = true := by
      intro p a b
      have : (List.range 5).all (fun m => plain (line (7479 + m)).2) = true := by decide +kernel
      have := List.all_eq_true.1 this (p - 7479) (List.mem_range.2 (by omega))
      rwa [show 7479 + (p - 7479) = p by omega] at this
    have h3 := T.on' H.setup hr (pl _ (by omega) (by omega)) (T.lt H.setup hr')
    refine ⟨?_, by rw [← Nat.add_assoc, h3, h2]; omega⟩
    have : i + m + 1 ≠ j := by intro e; rw [e] at h3; omega
    omega

theorem bar_line {p : Nat} (h : p = 6504 ∨ p = 6532) : line p = (none, .barWarp (.imm full)) := by rcases h with rfl | rfl <;> rfl

/-- **The round of a copy.** -/
theorem copy_round {f s : H.E} {v : Val} (hp : (H.st t i).pc ∈ copyLines) (past : H.Past t i) (hlen : i < (H.runs t).length)
    (hs : H.X.ev s = .own t (t, i) 0 (.issue .bulkGroup)) (hf : H.X.ev f = .unit s ⟨gl k (work k t.1 3) 128, .read .weak (.feed (.map (work k t.1 3))) v⟩)
    (hc : L.1 = t.1) (hw : wp L = wp t) :
    ∃ b, b < (H.runs L).length ∧ H.Past L b ∧ (H.st L b).pc = 6532 ∧ (H.st L b).regs 7308 = (H.st t i).regs 7308 ∧
      (∀ j < b, H.Seeds L 3 j ∨ H.Edits L 3 j → ∀ e p z, H.X.ev e = .own L (L, j) p z → e ≠ f ∧ H.X.Cause e f) ∧
      ∀ j, b ≤ j → H.Seeds L 3 j ∨ H.Edits L 3 j → ∀ e p z, H.X.ev e = .own L (L, j) p z → H.X.Cause f e := by
  have T := H.st_tape t
  have w11 : wp t = 11 := at_out hlen.le past le_rfl (by rcases copy_lines hp with h | h <;> rw [h] <;> rfl)
  have hlt : (H.st t i).pc < Site.length := by rcases copy_lines hp with h | h <;> rw [h] <;> decide
  obtain ⟨s2, h1, h2, h3⟩ := since (H := H) (t := t) (I := [(6533, 7494)]) (X := [(6532, 6533)]) (by decide +kernel) (by decide) hlen.le hlt (by rcases copy_lines hp with h | h <;> rw [h] <;> rfl)
  simp only [List.mem_singleton, Prod.mk.injEq] at h2
  have hr2 := List.getElem?_eq_getElem (l := H.runs t) (i := s2) (by omega)
  have well := H.out_well w11 past
  have isb : ∀ {u : Thread k} {j}, (H.st u j).pc = 6504 ∨ (H.st u j).pc = 6532 → line (H.st u j).pc = (none, .barWarp (.imm full)) := fun h => bar_line h
  obtain ⟨b, sb, hsb, hm, hpb, hmeet, cr⟩ := H.crosses hr2 (isb (.inr h2.1)) (well s2 h1 _ hr2 (by rw [isb (.inr h2.1)]; rfl)) (past s2 h1) hc hw
  have hbl := (List.getElem?_eq_some_iff.1 hsb).1
  have mask : ∀ {u : Thread k} {j} {s : Rec}, (H.runs u)[j]? = some s → (∃ l o ins, MeetR s l o ins) → (line (H.st u j).pc).2.mask.isSome := fun hs ⟨_, _, _, h⟩ => by
    rw [(H.offer hs h).2.2.1]; rfl
  have gt := (H.out_agree w11 hc hw (I := s2) (I' := b) (by omega) hbl (past.mono h1.le) hpb (by rw [isb (.inr h2.1)]; rfl) (mask hsb hmeet) hm.symm).1
  have hpc : (H.st L b).pc = (H.st t s2).pc := gt.2.symm
  have tk : (H.st L b).regs 7308 = (H.st t i).regs 7308 := by
    rw [← gt.1.same 7308 (by decide +kernel)]
    have : ∀ j, s2 + 1 ≤ j → j ≤ i → (H.st t j).regs 7308 = (H.st t s2).regs 7308 := by
      intro j h4
      induction j, h4 using Nat.le_induction with
      | base => intro _; exact (T.went H.setup hr2).keep 7308 (by rw [h2.1]; decide +kernel)
      | succ j h4 ih =>
        intro h5
        rw [← ih (by omega)]
        refine (T.went H.setup (List.getElem?_eq_getElem (l := H.runs t) (i := j) (by omega))).keep 7308 fun hm => ?_
        have hd := (defs_iff (T.lt H.setup (List.getElem?_eq_getElem (l := H.runs t) (i := j) (by omega))) (r := 7308) (by decide)).2 hm
        have := h3 j (by omega) (by omega)
        rw [show defsOf 7308 = [6427, 7499] by decide +kernel] at hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with h | h <;> rw [h] at this <;> cases this
    exact (this i (by omega) le_rfl).symm
  obtain ⟨a, e, x, y, ha, he, ta, te, path⟩ := cr hpc
  have own_acc : ∀ {j}, H.Seeds L 3 j ∨ H.Edits L 3 j → ∀ {e p z}, H.X.ev e = .own L (L, j) p z → H.X.proxy e = .generic ∧ H.X.tcgen05 e = false := by
    intro j hs e p z he
    rcases hs with hs | hs
    · obtain ⟨_, -, rfl, rfl⟩ := seed_own hs he
      exact ⟨by simp [Exec.proxy, he], by simp [Exec.tcgen05, he]⟩
    · obtain ⟨_, _, rfl, rfl⟩ := edit_own hs he
      exact ⟨by simp [Exec.proxy, he], by simp [Exec.tcgen05, he]⟩
  refine ⟨b, hbl, hpb, hpc.trans h2.1, tk, fun j hj hs' e' p z he' => ?_, fun j hj hs' e' p z he' => ?_⟩
  · obtain ⟨g1, g2⟩ := own_acc hs' he'
    have n0 : 7479 ≤ (H.st t i).pc := by rcases copy_lines hp with h | h <;> omega
    have n1 : s2 + 1 < i := by
      rcases (show s2 + 1 ≤ i by omega).lt_or_eq with h | h
      · exact h
      · rw [← h, h2.2] at n0; omega
    have hr3 := List.getElem?_eq_getElem (l := H.runs t) (i := s2 + 1) (by omega)
    have p4 : (H.st t (s2 + 2)).pc = 6534 := by
      have := T.on' H.setup hr3 (by rw [h2.2]; rfl) (T.lt H.setup (List.getElem?_eq_getElem (l := H.runs t) (i := s2 + 2) (by omega)))
      rw [this, h2.2]
    have n2 : s2 + 2 < i := by
      rcases (show s2 + 2 ≤ i by omega).lt_or_eq with h | h
      · exact h
      · rw [← h, p4] at n0; omega
    obtain ⟨q, hq⟩ := act (H := H) (t := t) (i := s2 + 1) (by omega) (past.mono (by omega)) h2.2 (a := .fence (.tmapRelease none)) rfl (fun _ _ => rfl)
    obtain ⟨g, hg⟩ := act (H := H) (t := t) (i := s2 + 2) (by omega) (past.mono (by omega)) p4 (a := .tmapAcquire (.disp 7345 64 (0 : Nat))) (x := .fence (.tmapAcquire (work k t.1 3))) (z := (H.st t (s2 + 2)).adv) rfl (fun _ _ => by
      have hv := (known_work hlen.le past).get (i := s2 + 2) (by omega) p4 7345 rfl (by decide +kernel)
      have b1 := (H.setup.work_bounds t.1.isLt (j := 3) (by decide))
      have b2 := H.setup.below .work
      simp only [Instr.step, disp_val hv (show work k t.1 3 + 0 < 2 ^ 64 by omega), Nat.add_zero, Option.bind_eq_bind, Option.bind_some]
      rw [H.setup.glBytes t (H.setup.buffer .work) b1.1 b1.2.1 (by decide) (by decide) (Nat.mod_one _)]
      rfl)
    have p1 := ord he' ha hj g2 ta
    have p2 := ord he hq (by omega) te (by simp [Exec.tcgen05, hq])
    exact edit_before g1 hq hg hs (by simp [AsyncOp.tcgen05, AsyncOp.committed]) hf (by omega) n2 ((p1.trans path).trans p2)
  · obtain ⟨g1, g2⟩ := own_acc hs' he'
    have TL := H.st_tape L
    have hbp := hpc.trans h2.1
    have hjl : j < (H.runs L).length := by rcases hs' with h | h <;> exact h.2.2
    have pastj := H.past_of he'
    have rgn : 6505 ≤ (H.st L j).pc ∧ (H.st L j).pc ≤ 6527 := by
      rcases hs' with hs' | hs'
      · exfalso
        have h1 := (lines3 hs'.2.1).1 hs'.1
        have := left (H := H) (t := L) (I := [(0, 6449)]) (by decide +kernel) (i := b) (j := j) (by rw [hbp]; rfl) hj hjl.le (TL.lt H.setup (List.getElem?_eq_getElem hjl))
        rw [← Bool.not_eq_true, inS_iff] at this; simp at this; omega
      · have := (lines3 hs'.2.1).2 hs'.1; omega
    obtain ⟨j3, h4, h5, h6⟩ := since (H := H) (t := L) (I := [(6505, 6532)]) (X := [(6504, 6505)]) (by decide +kernel) (by decide) hjl.le (TL.lt H.setup (List.getElem?_eq_getElem hjl)) (by rw [inS_iff]; simp; omega)
    simp only [List.mem_singleton, Prod.mk.injEq] at h5
    have hbj : b < j := by
      rcases hj.lt_or_eq with h | rfl
      · exact h
      · omega
    have nb := TL.on' H.setup (List.getElem?_eq_getElem hbl) (by rw [hbp]; rfl) (TL.lt H.setup (List.getElem?_eq_getElem (l := H.runs L) (i := b + 1) (by omega)))
    have h7 : b < j3 := by
      by_contra h
      rcases (show j3 ≤ b by omega).lt_or_eq with h | rfl
      · have := h6 (b + 1) (by omega) (by omega)
        rw [nb, hbp] at this; revert this; decide
      · omega
    have hr3 := List.getElem?_eq_getElem (l := H.runs L) (i := j3) (by omega)
    have wellL := H.out_well (hw.trans w11) pastj
    obtain ⟨j4, s4, hs4, hm4, hp4, hme4, cr4⟩ := H.crosses (t := L) (u := t) hr3 (isb (.inl h5.1)) (wellL j3 h4 _ hr3 (by rw [isb (.inl h5.1)]; rfl)) (pastj j3 h4) hc.symm hw.symm
    have hj4 := (List.getElem?_eq_some_iff.1 hs4).1
    have hpc4 : (H.st t j4).pc = (H.st L j3).pc :=
      (H.out_agree (hw.trans w11) hc.symm hw.symm (I := j3) (I' := j4) (by omega) hj4 (pastj.mono h4.le) hp4 (by rw [isb (.inl h5.1)]; rfl) (mask hs4 hme4) hm4.symm).1.2.symm
    have h8 : s2 < j4 := by
      by_contra h
      have m1 := T.mono H.setup (i := j4) (j := s2) (by omega) (by omega)
      have m2 := TL.counts H.setup hsb hmeet
      have m3 := TL.mono H.setup (i := b + 1) (j := j3) h7 (by omega)
      omega
    have h9 : i < j4 := by
      by_contra h
      have := h3 j4 h8 (by omega)
      rw [hpc4, h5.1] at this; revert this; decide
    have go := after_copy hp h9 hj4 (by rw [hpc4, h5.1]; omega)
    obtain ⟨a', e'', _, _, ha', he'', ta', te', path'⟩ := cr4 hpc4
    have n0 := copy_lines hp
    obtain ⟨g3, g4⟩ := go (7483 - (H.st t i).pc) (by omega)
    obtain ⟨g5, g6⟩ := go (7484 - (H.st t i).pc) (by omega)
    obtain ⟨c, hcm⟩ := act (H := H) (t := t) (by omega) (hp4.mono g3) (g4.trans (by omega : _ = 7483)) (a := .groupCommit true) rfl (fun _ _ => rfl)
    obtain ⟨wt, hwt⟩ := act (H := H) (t := t) (by omega) (hp4.mono g5) (g6.trans (by omega : _ = 7484)) (a := .asyncWait (.group true 0)) rfl (fun _ _ => rfl)
    have q1 := ord hwt ha' g5 (by simp [Exec.tcgen05, hwt]) ta'
    have q2 := ord he'' he' h4 te' g2
    exact before_edit g1 hs hf hcm hwt (by omega) (by omega) ((q1.trans path').trans q2)

end History
end Lachesis.GatedDelta
