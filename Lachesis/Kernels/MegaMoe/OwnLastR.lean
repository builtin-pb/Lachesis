import Kernels.MegaMoe.OwnLastE
import Kernels.MegaMoe.OwnMb

/-! # The barriers of the last copy

A warp uses its two slots by turns. Turn `n` is phase `n / 2` of the barrier of slot `n % 2`: one arrival, one copy, and every lane's wait. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem lastMb_at {i : Nat} : lastMb (8 + i / 2) (i % 2) = 205776 + 8 * i := by unfold lastMb; omega
theorem lastMb_is {w s i : Nat} (h : lastMb w s = 205776 + 8 * i) (hw : 8 ≤ w) (hs : s < 2) : w = 8 + i / 2 ∧ s = i % 2 := by unfold lastMb at h; omega

namespace World
/-- **A lane past a turn has waited for it itself.** -/
theorem late_back {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i j m s : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (hc : W.H.tcgen05 e = false) (hs : s < 2) (hn : 2 * m + s < trnL W t i) (hw8 : 8 ≤ wp t) :
    ∃ q, (lastP W t.1 (2 * (wp t - 8) + s)).wait () (m + 1) q ∧ W.H.Before q e ∧ W.H.BasePath q e := by
  have T := W.way t
  have hi := ev_lt he
  have hp := past_of he
  obtain ⟨i2, i1, i3, i4⟩ := visit_no hn
  have i3 : W.pc t i2 = 5801 := i3
  obtain ⟨j0, j3, -⟩ := T.at_ (q := 5626) (show i2 ≤ _ by omega) i3 (by decide) (by rw [tail_dom.2.1]; decide) (by decide)
  obtain ⟨x, rfl⟩ : ∃ x, i2 = x + 175 := ⟨i2 - 175, by omega⟩
  have b2 : W.pc t x = 5626 := j3
  have b3 : x < (W.runs t).length := by omega
  have b4 : W.Past t x := hp.mono (by omega)
  have b5 : W.Done t x := hp _ (by omega)
  have e2 : trnL W t x = 2 * m + s := (T.cnt_same (Nat.le_add_right ..) fun q q1 q2 hq => by
    obtain ⟨y, y1, rfl⟩ : ∃ y < 175, q = x + y := ⟨q - x, by omega, by omega⟩
    obtain ⟨-, g3, -⟩ := T.at_ (q := 5626 + y) (show x + 175 ≤ _ by omega) i3 (by decide) (by rw [tail_dom.2.1]; omega) (by omega)
    rw [show x + 175 - (5801 - (5626 + y)) = x + y by omega, hq] at g3; omega).trans i4
  obtain ⟨u0, u1, hrec⟩ := last_wait b3 b4 b2 (done_valid TN b3 b5)
  obtain ⟨q, hq⟩ := b5 ((own_of (List.getElem?_eq_getElem b3)).2 (by rw [hrec]; rfl) : ownAt W.runs t x 1 0 = some _)
  have hqe := po hq he (.inl (by omega))
  refine ⟨q, ⟨t, x, u1, rfl, by omega, b3, b2, by rw [e2]; omega, ?_⟩, ?_, path hq he (.inl (by omega)) (tc_read hq) hc⟩
  · rw [hq, e2, show (2 * m + s) % 2 = s by omega, show (2 * m + s) / 2 = m by omega]
    rw [show lastMb (wp t) s = 205776 + 8 * (2 * (wp t - 8) + s) from rfl]
  · exact .single (.inl (.inl ⟨.inl (by simp [Exec.blocks, Exec.acc?, hq, Op.blocks, Op.mapR]), hqe, .inl (by simp [Exec.acq, Exec.acc?, hq, Op.acq, Op.mapR])⟩))

/-- **Who writes a barrier of the last copy**: the lane that sets it up, or a turn's arrival or copy. -/
theorem last_writes {N : Nat → Nat} (TN : Totals W N) {a : W.E} {c o i : Nat} (hi16 : i < 16) (hi : ¬W.H.IsInit a) (hwr : W.H.Writes a) (h1 : 205776 + 8 * i ≤ o) (h2 : o < 205776 + 8 * i + 8) (hl : W.H.In a (sm c o)) :
    (∃ (t : Thread k) (j : Nat) (n : MbCount), t.1.val = c ∧ W.pc t j = 199 + 2 * i ∧ j < (W.runs t).length ∧ W.Past t j ∧ W.H.ev a = .own t (t, j) 0 (.acc ⟨mb c (205776 + 8 * i), .fresh n⟩)) ∨ ∃ m p, (lastP W c i).arr () m p a := by
  rcases shut TN shutsB (by decide) (by decide) hl hi (.inr hwr) (by omega) (by omega) with ⟨t, j0, hil, hp, hpc, e0, j, y, he0, hroot⟩ | ⟨i0, b, hev, hbw⟩
  swap
  · exfalso; unfold Exec.Writes at hwr; rw [hev] at hwr; simp only [Exec.acc?, hev, Option.any_some] at hwr; rw [hbw] at hwr; cases hwr
  have hv := valid_ev TN he0
  have hr := List.getElem?_eq_getElem hil
  have own_ : ∀ {z : Ev Loc}, (W.runs t)[j0] = ⟨[[z]], []⟩ → e0 = a ∧ W.H.ev a = .own t (t, j0) 0 z := fun {z} h => by
    obtain ⟨rfl, rfl, h4⟩ := only_ev (hr.trans (congrArg some h)) he0
    rcases hroot with rfl | h3
    · exact ⟨rfl, he0⟩
    · exact absurd h3 (h4 a)
  have inl : ∀ {fp : List Loc}, W.H.fp a = fp → sm c o ∈ fp := fun h => h ▸ hl
  have here : ∀ {s : Nat}, sm c o ∈ mb t.1 (lastMb (wp t) s) → 8 ≤ wp t → s < 2 → t.1.val = c ∧ wp t = 8 + i / 2 ∧ s = i % 2 ∧ lastMb (wp t) s = 205776 + 8 * i := fun {s} h h8 hs => by
    obtain ⟨h4, h5, h6⟩ := mem_mb.1 h
    have e : lastMb (wp t) s = 205776 + 8 * i := by unfold lastMb at *; omega
    obtain ⟨h7, h8⟩ := lastMb_is e h8 hs
    exact ⟨h4.symm, h7, h8, e⟩
  simp only [mbB, List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hpc
  have hpc : W.pc t j0 = 135 ∨ (∃ q < 16, 199 + 2 * q = W.pc t j0) ∨ W.pc t j0 = 5507 ∨ W.pc t j0 = 5508 ∨ W.pc t j0 = 5613 ∨ W.pc t j0 = 5614 ∨ W.pc t j0 = 5626 := by
    exact hpc.elim (fun h => h.elim .inl fun h => .inr (.inl h)) fun h => .inr (.inr h)
  rcases hpc with h | ⟨q, hq, h⟩ | h | h | h | h | h
  · exfalso
    obtain ⟨g1, g2, n, g3, hrec⟩ := init_row hil hp h
    obtain ⟨rfl, hev⟩ := own_ hrec
    obtain ⟨h4, h5, h6⟩ := mem_mb.1 (inl (by unfold Exec.fp; rw [hev]; rfl))
    omega
  · left
    have hx : (199 + 2 * q, 205776 + 8 * q, 1, 1) ∈ inits := by unfold inits; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩))
    obtain ⟨g1, n, g3, hrec⟩ := init_at hx hil hp h.symm
    obtain ⟨rfl, hev⟩ := own_ hrec
    obtain ⟨h4, h5, h6⟩ := mem_mb.1 (inl (by unfold Exec.fp; rw [hev]; rfl))
    obtain rfl : q = i := by omega
    exact ⟨t, j0, n, h4.symm, h.symm, hil, hp, by rw [hev, h4]⟩
  · right
    have h8 := tail_warp hil hp (by omega)
    obtain ⟨rfl, rfl, -, ls, ld, r, w', u0, u1, g1, g2, g3, g4, g5, g6, g7⟩ := last_events TN h he0
    rcases hroot with rfl | h3
    · exfalso; unfold Exec.Writes at hwr; rw [he0] at hwr; simp [Exec.acc?, he0] at hwr
    obtain ⟨b, hb⟩ := issue_unit h3
    rcases g6 hb with rfl | rfl | rfl
    · exfalso; unfold Exec.Writes at hwr; rw [g1] at hwr; simp [Exec.acc?, g1, Op.writes] at hwr
    · exfalso
      obtain ⟨o', h4, h5, h6⟩ := g4 _ (inl (by unfold Exec.fp; rw [g2]))
      obtain ⟨-, rfl⟩ := sm_inj h4
      have := W.wp_lt t
      unfold lastAt at h6; omega
    · obtain ⟨h4, h5, h6, h7⟩ := here (inl (by unfold Exec.fp; rw [hb]; rfl)) h8 (Nat.mod_lt _ (by decide))
      exact ⟨trnL W t j0 / 2, 1, t, j0, 0, -4096, e0, h4, h5, hil, hp, by omega, by rw [h]; decide, .inr ⟨_, he0, by rw [hb, h7, h4]⟩⟩
  · right
    have h8 := tail_warp hil hp (by omega)
    obtain ⟨u, hrec⟩ := last_arr hil hp h hv
    obtain ⟨rfl, hev⟩ := own_ hrec
    obtain ⟨h4, h5, h6, h7⟩ := here (inl (by unfold Exec.fp; rw [hev]; rfl)) h8 (Nat.mod_lt _ (by decide))
    exact ⟨trnL W t j0 / 2, 0, t, j0, 1, 4096, e0, h4, h5, hil, hp, by omega, by rw [h]; decide, .inl ⟨rfl, u, by rw [hev, h7, h4]⟩⟩
  · exact ((late_done j0 hil.le hp).2.2 (by omega)).elim
  · exact ((late_done j0 hil.le hp).2.2 (by omega)).elim
  · exfalso
    obtain ⟨u0, u1, hrec⟩ := last_wait hil hp h hv
    rcases hroot with rfl | h3
    · obtain ⟨i1, n, rc, g1, g2, g3⟩ := own_pos he0
      cases g1; rw [hr, hrec] at g2; cases g2
      unfold Exec.Writes at hwr; rw [he0] at hwr
      match j, n, g3 with
      | 0, 0, g3 => simp at g3; subst g3; simp [Exec.acc?, he0, Op.writes, Op.mapR] at hwr
      | 0, n + 1, g3 => simp at g3
      | 1, 0, g3 => simp at g3; subst g3; simp [Exec.acc?, he0, Op.writes, Op.mapR] at hwr
      | 1, n + 1, g3 => simp at g3
      | j + 2, _, g3 => simp at g3
    · obtain ⟨b, hb⟩ := issue_unit h3
      obtain ⟨t', n', u, j', rc', b0, x', g1, g2, g3, -⟩ := unit_pos hb
      rw [he0] at g3; cases g3
      rw [hr, hrec] at g1; cases g1
      simp at g2

/-- **Who reads it**: the turns' waits. -/
theorem last_reads {N : Nat → Nat} (TN : Totals W N) {a : W.E} {c o i : Nat} (hi16 : i < 16) (hi : ¬W.H.IsInit a) (hrd : W.H.Reads a) (hnw : ¬W.H.Writes a) (h1 : 205776 + 8 * i ≤ o) (h2 : o < 205776 + 8 * i + 8) (hl : W.H.In a (sm c o)) : Asks W c (205776 + 8 * i) a := by
  have inl : ∀ {fp : List Loc}, W.H.fp a = fp → sm c o ∈ fp := fun h => h ▸ hl
  rcases shut TN shutsB (by decide) (by decide) hl hi (.inl hrd) (by omega) (by omega) with ⟨t, j0, hil, hp, hpc, e0, j, y, he0, hroot⟩ | ⟨i0, b, hev, hbw⟩
  swap
  · exfalso
    obtain ⟨t, i', y, g1, g2, g3, g4, g5 | g5⟩ := feeds TN hev hbw (inl (by unfold Exec.fp; rw [hev]))
    · obtain ⟨δ, hx⟩ : ∃ δ, (W.pc t i', δ) ∈ pullOut := by
        simp only [rowOuts, List.mem_cons, List.not_mem_nil, or_false] at g5
        rcases g5 with h | h | h <;> rw [h]
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨2048, by decide⟩
      obtain ⟨-, -, -, ls, ld, r, w', u0, vd, k1, k2, k3, -, k5, -, k7⟩ := out_events TN hx g1
      rcases k5 hev with rfl | rfl
      · obtain ⟨o', h4, h5, h6⟩ := k3 _ (inl (by unfold Exec.fp; rw [k1]))
        obtain ⟨-, rfl⟩ := sm_inj h4
        have hδ : δ ≤ 2048 := by simp only [pullOut, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx; omega
        have := pull_warp g2 g3 (by simp only [pullOut, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx; omega)
        unfold rowAt at h6; omega
      · rw [k2] at hev; cases hev; cases hbw
    · omega
  have hv := valid_ev TN he0
  have hr := List.getElem?_eq_getElem hil
  have wr1 : ∀ {z : Access Loc Empty .thread}, (W.runs t)[j0] = ⟨[[.acc z]], []⟩ → z.op.writes = true → False := fun {z} h hz => by
    obtain ⟨rfl, rfl, h4⟩ := only_ev (hr.trans (congrArg some h)) he0
    rcases hroot with rfl | h3
    · refine hnw ?_
      unfold Exec.Writes; rw [he0]
      rcases z with ⟨f, op⟩
      cases op <;> simp [Exec.acc?, he0, Op.writes, Op.mapR] at hz ⊢
    · exact absurd h3 (h4 a)
  simp only [mbB, List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hpc
  have hpc : W.pc t j0 = 135 ∨ (∃ q < 16, 199 + 2 * q = W.pc t j0) ∨ W.pc t j0 = 5507 ∨ W.pc t j0 = 5508 ∨ W.pc t j0 = 5613 ∨ W.pc t j0 = 5614 ∨ W.pc t j0 = 5626 := by
    exact hpc.elim (fun h => h.elim .inl fun h => .inr (.inl h)) fun h => .inr (.inr h)
  rcases hpc with h | ⟨q, hq, h⟩ | h | h | h | h | h
  · obtain ⟨g1, g2, n, g3, hrec⟩ := init_row hil hp h
    exact (wr1 hrec rfl).elim
  · have hx : (199 + 2 * q, 205776 + 8 * q, 1, 1) ∈ inits := by unfold inits; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩))
    obtain ⟨g1, n, g3, hrec⟩ := init_at hx hil hp h.symm
    exact (wr1 hrec rfl).elim
  · exfalso
    obtain ⟨rfl, rfl, -, ls, ld, r, w', u0, u1, g1, g2, g3, g4, g5, g6, g7⟩ := last_events TN h he0
    rcases hroot with rfl | h3
    · unfold Exec.Reads at hrd; simp [Exec.acc?, he0] at hrd
    obtain ⟨b, hb⟩ := issue_unit h3
    rcases g6 hb with rfl | rfl | rfl
    · obtain ⟨o', -, -, h4⟩ := g3 _ (inl (by unfold Exec.fp; rw [g1]))
      obtain ⟨_, _, _, _, _, h5⟩ := allocLoc_byte h4
      rw [sm_def] at h5; cases h5
    · exact hnw (by unfold Exec.Writes; rw [g2]; simp [Exec.acc?, g2, Op.writes])
    · exact hnw (by unfold Exec.Writes; rw [hb]; simp [Exec.acc?, hb, Op.writes, Access.signal])
  · obtain ⟨u, hrec⟩ := last_arr hil hp h hv
    exact (wr1 hrec rfl).elim
  · exact ((late_done j0 hil.le hp).2.2 (by omega)).elim
  · exact ((late_done j0 hil.le hp).2.2 (by omega)).elim
  · obtain ⟨u0, u1, hrec⟩ := last_wait hil hp h hv
    have h8 := tail_warp hil hp (by omega)
    have h242 : 242 ≤ W.pc t j0 := by omega
    rcases hroot with rfl | h3
    · obtain ⟨i1, n, rc, g1, g2, g3⟩ := own_pos he0
      cases g1; rw [hr, hrec] at g2; cases g2
      have fin : ∀ {sem : Strength Rd} {u : Use .thread} {v : Val}, y = .acc ⟨mb t.1 (lastMb (wp t) (trnL W t j0 % 2)), .read sem u v⟩ → t.1.val = c ∧ lastMb (wp t) (trnL W t j0 % 2) = 205776 + 8 * i := fun h => by
        obtain ⟨h4, h5, h6⟩ := mem_mb.1 (inl (by unfold Exec.fp; rw [he0, h]; rfl))
        exact ⟨h4.symm, by unfold lastMb at *; omega⟩
      match j, n, g3 with
      | 0, 0, g3 =>
        simp at g3; obtain ⟨h7, h8⟩ := fin g3.symm
        exact ⟨t, j0, 0, _, _, _, _, by rw [he0, ← g3, h7, h8], .inl rfl, h242, h7⟩
      | 0, n + 1, g3 => simp at g3
      | 1, 0, g3 =>
        simp at g3; obtain ⟨h7, h8⟩ := fin g3.symm
        exact ⟨t, j0, 1, _, _, _, _, by rw [he0, ← g3, h7, h8], .inr ⟨rfl, _, _, rfl⟩, h242, h7⟩
      | 1, n + 1, g3 => simp at g3
      | j + 2, _, g3 => simp at g3
    · exfalso
      obtain ⟨b, hb⟩ := issue_unit h3
      obtain ⟨t', n', u, j', rc', b0, x', g1, g2, g3, -⟩ := unit_pos hb
      rw [he0] at g3; cases g3
      rw [hr, hrec] at g1; cases g1
      simp at g2
end World
end Lachesis.MegaMoe
