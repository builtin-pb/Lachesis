import Kernels.MegaMoeEightGpus.OwnLastE

/-! # Who uses the barriers of the last copies -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}
theorem inits_last {i : Nat} (h : i < 16) : (236 + 2 * i, 229600 + 8 * i, 1, 1) ∈ inits := by
  unfold inits; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 h, rfl⟩))

namespace World
/-- **A lane past a round has waited for it itself.** -/
theorem late_back (TN : ToldAll W) {t : Thread k} {i j m s : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (hc : W.H.tcgen05 e = false) (hs : s < 2) (hn : 2 * m + s < trnL W t i) (hw8 : 8 ≤ wp t) :
    ∃ q, (lastP W t.1 (2 * (wp t - 8) + s)).wait () (m + 1) q ∧ W.H.Before q e ∧ W.H.BasePath q e := by
  have T := W.way t
  have hi := ev_lt he
  have hp := past_of he
  obtain ⟨i2, i1, i3, i4⟩ := visit_no hn
  have i3 : W.pc t i2 = 6361 := i3
  obtain ⟨j0, j3, -⟩ := T.at_ (q := 6060) (show i2 ≤ _ by omega) i3 (by decide) (by rw [last_heads.1]; decide) (by decide)
  obtain ⟨x, rfl⟩ : ∃ x, i2 = x + 301 := ⟨i2 - 301, by omega⟩
  have b2 : W.pc t x = 6060 := j3
  have b3 : x < (W.runs t).length := by omega
  have b4 : W.Past t x := hp.mono (by omega)
  have b5 : W.Done t x := hp _ (by omega)
  have e2 : trnL W t x = 2 * m + s := (T.cnt_same (Nat.le_add_right ..) fun q q1 q2 hq => by
    obtain ⟨y, y1, rfl⟩ : ∃ y < 301, q = x + y := ⟨q - x, by omega, by omega⟩
    obtain ⟨-, g3, -⟩ := T.at_ (q := 6060 + y) (show x + 301 ≤ _ by omega) i3 (by decide) (by rw [last_heads.1]; omega) (by omega)
    rw [show x + 301 - (6361 - (6060 + y)) = x + y by omega, hq] at g3; omega).trans i4
  obtain ⟨u0, u1, hrec⟩ := last_wait b3 b4 b2 (done_valid TN b3 b5)
  obtain ⟨q, hq⟩ := b5 ((own_of (List.getElem?_eq_getElem b3)).2 (by rw [hrec]; rfl) : ownAt W.X.all t x 1 0 = some _)
  refine ⟨q, ⟨t, x, u1, rfl, by omega, b3, b2, by rw [e2]; omega, ?_⟩, ?_, path hq he (.inl (by omega)) (tc_read hq) hc⟩
  · rw [hq, e2, show (2 * m + s) % 2 = s by omega, show (2 * m + s) / 2 = m by omega]
    rw [show lastMb (wp t) s = 229600 + 8 * (2 * (wp t - 8) + s) from rfl]
  · exact .single (.inl (.inl ⟨.inl (by simp [Exec.blocks, Exec.acc?, hq, Op.blocks, Op.mapR]), po hq he (.inl (by omega)), .inl (by simp [Exec.acq, Exec.acc?, hq, Op.acq, Op.mapR])⟩))

/-- **What a use of a barrier of the last copies is**: the lane that sets it up, a round's arrival or copy, or a round's wait. -/
theorem last_uses (TN : ToldAll W) {a : W.E} {c o i : Nat} (hi16 : i < 16) (hi : ¬W.H.IsInit a) (hm : W.H.IsMemOp a) (h1 : 229600 + 8 * i ≤ o) (h2 : o < 229600 + 8 * i + 8) (hl : W.H.In a (sm k c o)) :
    (∃ (t : Thread k) (j : Nat) (n : MbCount), t.1.val = c ∧ W.pc t j = 236 + 2 * i ∧ j < (W.runs t).length ∧ W.Past t j ∧ W.H.ev a = .own t (t, j) 0 (.acc ⟨mb k c (229600 + 8 * i), .fresh n⟩)) ∨ (∃ m p, (lastP W c i).arr () m p a) ∨ Asks W c (229600 + 8 * i) a := by
  have hsm : smBytes = 229764 := rfl
  rcases shut TN shutsB (by decide) (by decide) hl hi hm (by omega) (by omega) with ⟨t, j0, hil, hp, hpc, e0, j, y, he0, hroot⟩ | ⟨i0, b, hev, hbw⟩
  swap
  · exfalso
    obtain ⟨t, i, y, g1, g2, g3, g4, g5 | g5⟩ := feeds TN hev hbw ((in_unit hev).1 hl)
    · obtain ⟨-, -, -, ls, r, w', u0, k1, k2, k3, -, k5⟩ := out_events TN g5 g1
      have := pull_warp g2 g3 (by omega)
      rcases k5 hev with rfl | rfl
      · obtain ⟨o', h4, h5, h6⟩ := k3 _ ((in_unit k1).1 hl)
        obtain ⟨-, rfl⟩ := sm_inj h4
        unfold rowAt at h6; omega
      · exact bufRun_sm ((in_unit k2).1 hl)
    · omega
  have hv := valid_ev TN he0
  have hr := List.getElem?_eq_getElem hil
  have here : ∀ {s : Nat}, sm k c o ∈ mb k t.1 (lastMb (wp t) s) → 8 ≤ wp t → s < 2 → t.1.val = c ∧ wp t = 8 + i / 2 ∧ s = i % 2 ∧ lastMb (wp t) s = 229600 + 8 * i := fun {s} h h8 hs => by
    obtain ⟨h4, h5, h6⟩ := mem_mb.1 h
    have e : lastMb (wp t) s = 229600 + 8 * i := by unfold lastMb at *; omega
    obtain ⟨h7, h8⟩ := lastMb_is e h8 hs
    exact ⟨h4.symm, h7, h8, e⟩
  have copy : W.pc t j0 = 5892 ∨ W.pc t j0 = 6047 → ∃ m p, (lastP W c i).arr () m p a := fun h => by
    have h8 := W.tail_warp hil.le hp (by omega)
    obtain ⟨rfl, rfl, -, r, w', u0, u1, g1, g2, g6, g7⟩ := tail_events h he0 hv
    rcases hroot with rfl | h3
    · exfalso; unfold Exec.IsMemOp Exec.Reads Exec.Writes at hm; rw [he0] at hm; simp [Exec.acc?, he0] at hm
    obtain ⟨b, hb⟩ := issue_unit h3
    rcases g6 hb with rfl | rfl | rfl
    · exact (bufRun_sm ((in_unit g1).1 hl)).elim
    · exfalso
      obtain ⟨-, h5, h6⟩ := Epi.mem_piece.1 ((in_unit g2).1 hl)
      have := (lastAt_ok (W.wp_lt t) h8 (s := bringL W t j0 % 2) (Nat.mod_lt _ (by decide))).1
      omega
    · obtain ⟨h4, h5, h6, h7⟩ := here ((in_unit hb).1 hl) h8 (Nat.mod_lt _ (by decide))
      exact ⟨bringL W t j0 / 2, 1, t, j0, 0, -7168, e0, h4, h5, hil, hp, by omega, by rcases h with h | h <;> rw [h] <;> decide, .inr ⟨_, he0, by rw [hb, h7, h4]; rfl⟩⟩
  have arr_ : W.pc t j0 = 5893 ∨ W.pc t j0 = 6048 → ∃ m p, (lastP W c i).arr () m p a := fun h => by
    have h8 := W.tail_warp hil.le hp (by omega)
    obtain ⟨u, hrec⟩ := last_arr hil hp h hv
    obtain ⟨rfl, hev⟩ := one_ev (hr.trans (congrArg some hrec)) he0 hroot
    obtain ⟨h4, h5, h6, h7⟩ := here ((in_own hev).1 hl) h8 (Nat.mod_lt _ (by decide))
    exact ⟨bringL W t j0 / 2, 0, t, j0, 1, 7168, e0, h4, h5, hil, hp, by omega, by rcases h with h | h <;> rw [h] <;> decide, .inl ⟨rfl, u, by rw [hev, h7, h4]⟩⟩
  simp only [mbB, List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hpc
  have hpc : W.pc t j0 = 135 ∨ (∃ q < 16, 236 + 2 * q = W.pc t j0) ∨ (W.pc t j0 = 5892 ∨ W.pc t j0 = 6047) ∨ (W.pc t j0 = 5893 ∨ W.pc t j0 = 6048) ∨ W.pc t j0 = 6060 := by
    rcases hpc with (h | h) | h | h | h | h | h <;> simp [h]
  rcases hpc with h | ⟨q, hq, h⟩ | h | h | h
  · exfalso
    obtain ⟨g1, g2, n, g3, hrec⟩ := init_row hil hp h
    obtain ⟨rfl, hev⟩ := one_ev (hr.trans (congrArg some hrec)) he0 hroot
    obtain ⟨h4, h5, h6⟩ := mem_mb.1 ((in_own hev).1 hl)
    omega
  · left
    obtain ⟨g1, n, g3, hrec⟩ := init_at (inits_last hq) hil hp h.symm
    obtain ⟨rfl, hev⟩ := one_ev (hr.trans (congrArg some hrec)) he0 hroot
    obtain ⟨h4, h5, h6⟩ := mem_mb.1 ((in_own hev).1 hl)
    obtain rfl : q = i := by omega
    exact ⟨t, j0, n, h4.symm, h.symm, hil, hp, by rw [hev, h4]⟩
  · exact .inr (.inl (copy h))
  · exact .inr (.inl (arr_ h))
  · right; right
    have h8 := W.tail_warp hil.le hp (by omega)
    obtain ⟨u0, u1, hrec⟩ := last_wait hil hp h hv
    obtain ⟨rfl, hy⟩ := wait_ev (hr.trans (congrArg some hrec)) he0 hroot
    rcases hy with rfl | rfl
    · obtain ⟨h4, -, -, h7⟩ := here ((in_own he0).1 hl) h8 (Nat.mod_lt _ (by decide))
      exact ⟨t, j0, j, _, _, _, _, by rw [he0, h7, h4], .inl rfl, by omega, h4⟩
    · obtain ⟨h4, -, -, h7⟩ := here ((in_own he0).1 hl) h8 (Nat.mod_lt _ (by decide))
      exact ⟨t, j0, j, _, _, _, _, by rw [he0, h7, h4], .inr ⟨rfl, _, _, rfl⟩, by omega, h4⟩
end World
end Lachesis.MegaMoeEightGpus
