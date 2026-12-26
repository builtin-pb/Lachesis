import Kernels.MegaMoe.OwnRow2
import Kernels.MegaMoe.OwnPar

/-! # The barrier of a warp's own place for rows

Each turn is a phase: one arrival, which says how many bytes will come, and one or two copies that bring them. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

theorem seat_lone : (pullSeat.all fun x => (lone1 ++ lone2).any (Nat.beq x.1 ·.1)) = true ∧ (pullWait.all fun p => (lone1 ++ lone2).any (Nat.beq p ·.1)) = true := by decide
theorem pullWait_ok : (pullWait.all fun p => match line p with
    | (none, .waitLoop .acquire .cta _ a .parity q _ _ _ _) => isAt p a [] (fun w r _ _ => sa r (205632 + 8 * w)) && isAt p q [105124] (fun _ _ _ σ => σ 105124)
    | _ => false) = true := by decide +kernel
theorem chosen800 : soleOk 793 800 = true ∧ straightOk 793 800 = true ∧ together 793 = true ∧ syncLs [806] = true ∧ flat 800 806 = true ∧ domOk 806 [(807, 847)] = true ∧ together 846 = true := by decide +kernel
theorem p806b : ∀ q < len, potOk (tab [(0, 552, 0), (616, 794, 0), (794, 807, 1), (807, 847, 0), (847, 852, 0), (5924, 5929, 0)]) [(793, 1), (806, -1)] q = true := tab_ok (by decide +kernel)

theorem pullWait_line {p : Nat} (hx : p ∈ pullWait) : ∃ x a q body p0 pos hint, line p = (none, .waitLoop .acquire .cta x a .parity q body p0 pos hint) ∧ isAt p a [] (fun w r _ _ => sa r (205632 + 8 * w)) = true ∧ isAt p q [105124] (fun _ _ _ σ => σ 105124) = true := by
  have h := List.all_eq_true.1 pullWait_ok _ hx
  split at h
  · rename_i hl
    rw [Bool.and_eq_true] at h
    exact ⟨_, _, _, _, _, _, _, hl, h.1, h.2⟩
  · cases h

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- The visit of number `n` to a line. -/
theorem visit_no {st : Nat → State} {K n : Nat} : ∀ {i : Nat}, n < cnt st K i → ∃ j < i, (st j).pc = K ∧ cnt st K j = n
  | 0, h => by simp [cnt] at h
  | i + 1, h => by
    by_cases h1 : n < cnt st K i
    · obtain ⟨j, h2, h3⟩ := visit_no h1; exact ⟨j, by omega, h3⟩
    · simp only [cnt] at h
      by_cases h2 : (st i).pc = K
      · rw [ite_eq_left h2] at h; exact ⟨i, Nat.lt_succ_self i, h2, by omega⟩
      · rw [ite_eq_right h2] at h; omega

/-- What a wait for the turn's rows records. -/
theorem pull_wait {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i ∈ pullWait) (hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) :
    ∃ u0 u1, (W.runs t)[i] = ⟨[[.acc ⟨mb t.1 (205632 + 8 * wp t), .read (.strong .relaxed .cta) (.test (.parity ((trn W t i + 1) % 2 == 0))) u0⟩], [.acc ⟨mb t.1 (205632 + 8 * wp t), .read (.strong .acquire .cta) (.wait (.parity ((trn W t i + 1) % 2 == 0))) u1⟩]], []⟩ := by
  obtain ⟨x, a, q, body, p0, pos, hint, hl, h⟩ := pullWait_line hpc
  have h24 : 395 ≤ W.pc t i ∧ W.pc t i < 847 := by simp only [pullWait, List.mem_cons, List.not_mem_nil, or_false] at hpc; omega
  have hw := pull_warp hi hp (by omega)
  have v1 := val hi hp rfl (by omega) _ _ h.1 (fun _ => rfl)
  have v2 := val hi hp rfl (by omega) _ _ h.2 (fun h => h _ (.head _))
  obtain ⟨v, l, vq, u0, u1, h1, h2, h3, h4⟩ := (W.nx (List.getElem?_eq_getElem hi)).rec_wait hl hv
  rw [v1] at h1; cases h1
  rw [mb_own W.set t (o := 205632 + 8 * wp t) (by unfold smBytes; omega) (by omega)] at h2; cases h2
  rw [v2, parity hi.le h24] at h3
  have h3 := Option.some.inj h3
  have e : Phase.parity.odd vq = ((trn W t i + 1) % 2 == 0) := by
    rw [← h3]; change (trn W t i % 2 % 2 == 1) = _
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega
  exact ⟨u0, u1, by rw [h4, e]⟩

/-- **A lane past a turn has heard all that the turn's wait did.** -/
theorem turn_back {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i j n : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (hc : W.H.tcgen05 e = false) (hn : n < trn W t i) :
    ∃ q, (pullP W t.1 (wp t)).wait () (n + 1) q ∧ W.H.Before q e ∧ W.H.BasePath q e := by
  have T := W.way t
  have hi := ev_lt he
  have hp := past_of he
  obtain ⟨a1, a2, a3, a5, a6, a7, a8⟩ := chosen800
  obtain ⟨i2, i1, i3, i4⟩ := visit_no hn
  obtain ⟨j1, j2, j3, j4⟩ := T.since_dom a7 (i := i2) (by omega) (by rw [i3]; decide) (T.pc_lt (by omega))
  have e1 : trn W t j1 = trn W t i2 := T.cnt_same j2.le fun m m1 m2 hm => by
    rcases Nat.lt_or_eq_of_le m1 with m1 | rfl
    · have g2 := j4 (m + 1) (by omega) m2
      rcases T.goes (i := m) (by omega) with g3 | ⟨g3, -⟩
      · rw [g3] at g2; revert g2; decide
      · rw [hm, show Warp.succs 846 (line 846).1 (line 846).2 = [847] by decide +kernel, List.mem_singleton] at g3
        rw [g3] at g2; revert g2; decide
    · rw [j3] at hm; cases hm
  have h0 : 0 < cnt (W.st t) 793 j1 := by
    have := T.pot p793 (i := j1) (by omega) (a := 1) (T.pc_lt (by omega)) (by rw [j3]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
  obtain ⟨u, J, b1, b2, b3, b4, b5, b6, b7⟩ := chosen a1 a2 (by decide) (by decide) a3 a5 a6 p806b (β := 1) (by decide) he hc (i' := j1) (by omega) j3 h0
  obtain ⟨u0, u1, hrec⟩ := pull_wait b3 b4 (by rw [b2]; decide) (done_valid TN b3 b5)
  obtain ⟨q, hq⟩ := b5 ((own_of (List.getElem?_eq_getElem b3)).2 (by rw [hrec]; rfl) : ownAt W.runs u J 1 0 = some _)
  have e2 : trn W u J = n := (b6 846 a8 (.inr (by decide))).trans (e1.trans i4)
  obtain ⟨c1, c2⟩ := b7 hq (tc_read hq)
  refine ⟨q, ⟨u, J, u1, congrArg Fin.val b1.1, b1.2, b3, by rw [b2]; decide, by rw [e2], ?_⟩, c2 (by simp [Exec.blocks, Exec.acc?, hq, Op.blocks, Op.mapR]) (by simp [Exec.acq, Exec.acc?, hq, Op.acq, Op.mapR]), c1⟩
  rw [hq, e2, b1.1, b1.2]
theorem seat_K {p a1 q : Nat} {x : Int} (h : (p, q, a1, x) ∈ pullSeat) : ∃ K, (p, K) ∈ lone1 ++ lone2 := by
  obtain ⟨y, h1, h2⟩ := List.any_eq_true.1 (List.all_eq_true.1 seat_lone.1 _ h)
  rw [Nat.beq_eq] at h2
  have h2 : p = y.1 := h2
  exact ⟨y.2, by rw [h2]; exact h1⟩
theorem seat_line {p a1 q : Nat} {x : Int} (h : (p, q, a1, x) ∈ pullSeat) : 425 ≤ p ∧ p < 575 ∧ p ∈ [438, 457] ∨ 687 ≤ p ∧ p < 847 ∧ p ∈ [700, 716, 727] := by
  simp only [pullSeat, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h | h | h | h <;> (obtain ⟨rfl, -⟩ := h; decide)

theorem seat_split {p q a1 : Nat} {x : Int} (h : (p, q, a1, x) ∈ pullSeat) : (a1 = 1 ∧ ∃ n : Nat, x = n ∧ (p, n) ∈ pullArr) ∨ (a1 = 0 ∧ x = -2048 ∧ ∃ δ, (p, δ) ∈ pullIn) := by
  simp only [pullSeat, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩
  · exact .inl ⟨rfl, 2048, rfl, by decide⟩
  · exact .inl ⟨rfl, 4096, rfl, by decide⟩
  · exact .inr ⟨rfl, rfl, 0, by decide⟩
  · exact .inr ⟨rfl, rfl, 0, by decide⟩
  · exact .inr ⟨rfl, rfl, 2048, by decide⟩

/-- What an arrival at the barrier records. -/
theorem pull_arr {t : Thread k} {i n : Nat} (hx : (W.pc t i, n) ∈ pullArr) (hi : i < (W.runs t).length) (hp : W.Past t i) (hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) :
    ∃ u, (W.runs t)[i] = ⟨[[.acc ⟨mb t.1 (205632 + 8 * wp t), .rmw (.strong (.relaxed, .release) .cta) (.mb 1 n) (some .ret) u⟩]], []⟩ := by
  obtain ⟨x, a, n', tx, hl, h1, h2, h3⟩ := pullArr_line hx
  have h24 : (395 ≤ W.pc t i ∧ W.pc t i < 847) ∧ n < 2 ^ 32 := by simp only [pullArr, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx; omega
  have hw := pull_warp hi hp (by omega)
  have v1 := val hi hp rfl (by omega) _ _ h1 (fun _ => rfl)
  have v2 := val hi hp rfl (by omega) _ _ h2 (fun _ => rfl)
  have v3 := val hi hp rfl (by omega) _ _ h3 (fun _ => rfl)
  obtain ⟨v, l, vn, c, vt, u, h1, h2, h3, h4, h5, h6⟩ := (W.nx (List.getElem?_eq_getElem hi)).rec_arrive hl hv
  rw [v1] at h1; cases h1
  rw [mb_own W.set t (o := 205632 + 8 * wp t) (by unfold smBytes; omega) (by omega)] at h2; cases h2
  rw [v2] at h3; cases h3
  rw [v3] at h5; cases h5
  have hc : c.1 = 1 := by
    have : mbCount (1 % 2 ^ 32) = some ⟨1, by decide⟩ := rfl
    rw [this] at h4; cases h4; rfl
  refine ⟨u, ?_⟩
  rw [h6, hc, Nat.mod_eq_of_lt h24.2]

/-- One event is all of a record of one. -/
theorem only_ev {t : Thread k} {i j : Nat} {e : W.E} {y z : Ev Loc} (hrec : (W.runs t)[i]? = some ⟨[[z]], []⟩) (he : W.H.ev e = .own t (t, i) j y) : j = 0 ∧ y = z ∧ ∀ e', W.H.issueOf e' ≠ some e := by
  obtain ⟨i1, n, rc, h1, h2, h3⟩ := own_pos he
  cases h1
  rw [hrec] at h2; cases h2
  have h4 : j = 0 ∧ y = z := by
    match j, n, h3 with
    | 0, 0, h3 => exact ⟨rfl, by simpa using h3.symm⟩
    | 0, n + 1, h3 => simp at h3
    | j + 1, _, h3 => simp at h3
  refine ⟨h4.1, h4.2, fun e' h' => ?_⟩
  obtain ⟨b, hb⟩ := issue_unit h'
  obtain ⟨t', n', u, j', rc', b0, x', g1, g2, g3, -⟩ := unit_pos hb
  rw [he] at g3; cases g3
  rw [hrec] at g1; cases g1
  simp at g2

/-- **Who writes a warp's barrier**: the lane that sets it up, or a turn's arrival or copy. -/
theorem pull_writes {N : Nat → Nat} (TN : Totals W N) {a : W.E} {c o w : Nat} (hw : w < 4) (hi : ¬W.H.IsInit a) (hwr : W.H.Writes a) (h1 : 205632 + 8 * w ≤ o) (h2 : o < 205632 + 8 * w + 8) (hl : W.H.In a (sm c o)) :
    (∃ (t : Thread k) (i : Nat) (n : MbCount), t.1.val = c ∧ ln t = w ∧ W.pc t i = 135 ∧ i < (W.runs t).length ∧ W.Past t i ∧ W.H.ev a = .own t (t, i) 0 (.acc ⟨mb c (205632 + 8 * w), .fresh n⟩)) ∨ ∃ m p, (pullP W c w).arr () m p a := by
  rcases shut TN shutsA (by decide) (by decide) hl hi (.inr hwr) (by omega) (by omega) with ⟨t, i, hil, hp, hpc, e0, j, y, he0, hroot⟩ | ⟨i0, b, hev, hbw⟩
  swap
  · exfalso; unfold Exec.Writes at hwr; rw [hev] at hwr; simp only [Exec.acc?, hev, Option.any_some] at hwr; rw [hbw] at hwr; cases hwr
  have hv := valid_ev TN he0
  have hr := List.getElem?_eq_getElem hil
  have own_ : ∀ {z : Ev Loc}, (W.runs t)[i] = ⟨[[z]], []⟩ → e0 = a ∧ W.H.ev a = .own t (t, i) 0 z := fun {z} h => by
    obtain ⟨rfl, rfl, h4⟩ := only_ev (hr.trans (congrArg some h)) he0
    rcases hroot with rfl | h3
    · exact ⟨rfl, he0⟩
    · exact absurd h3 (h4 a)
  have inl : ∀ {fp : List Loc}, W.H.fp a = fp → sm c o ∈ fp := fun h => h ▸ hl
  have copy : ∀ {δ p q : Nat}, (W.pc t i, δ) ∈ pullIn → (W.pc t i, p, 0, (-2048 : Int)) ∈ pullSeat → ∃ m p, (pullP W c w).arr () m p a := fun {δ p q} hx hs => by
    obtain ⟨rfl, rfl, -, ls, ld, r, w', u0, u1, g1, g2, g3, g4, g5, g6, g7⟩ := in_events TN hx he0
    rcases hroot with rfl | h3
    · exfalso; unfold Exec.Writes at hwr; rw [he0] at hwr; simp [Exec.acc?, he0] at hwr
    obtain ⟨b, hb⟩ := issue_unit h3
    rcases g6 hb with rfl | rfl | rfl
    · exfalso; unfold Exec.Writes at hwr; rw [g1] at hwr; simp [Exec.acc?, g1, Op.writes] at hwr
    · exfalso
      obtain ⟨o', h4, h5, h6⟩ := g4 _ (inl (by unfold Exec.fp; rw [g2]))
      obtain ⟨-, rfl⟩ := sm_inj h4
      have hδ : δ ≤ 2048 := by simp only [pullIn, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx; omega
      have := pull_warp hil hp (by simp only [pullIn, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx; omega)
      unfold rowAt at h6; omega
    · obtain ⟨h4, h5, h6⟩ := mem_mb.1 (inl (by unfold Exec.fp; rw [hb]; rfl))
      have h7 : wp t = w := by omega
      exact ⟨_, p, t, i, 0, -2048, e0, h4.symm, h7, hil, hp, rfl, hs, .inr ⟨_, he0, by rw [hb, h4, h7]⟩⟩
  have arrv : ∀ {n p : Nat}, (W.pc t i, n) ∈ pullArr → (W.pc t i, p, 1, (n : Int)) ∈ pullSeat → ∃ m p, (pullP W c w).arr () m p a := fun {n p} hx hs => by
    obtain ⟨u, hrec⟩ := pull_arr hx hil hp hv
    obtain ⟨rfl, hev⟩ := own_ hrec
    obtain ⟨h4, h5, h6⟩ := mem_mb.1 (inl (by unfold Exec.fp; rw [hev]; rfl))
    have h7 : wp t = w := by omega
    exact ⟨_, p, t, i, 1, n, e0, h4.symm, h7, hil, hp, rfl, hs, .inl ⟨rfl, u, by rw [hev, h4, h7]⟩⟩
  have wait : W.pc t i ∈ pullWait → False := fun hx => by
    obtain ⟨u0, u1, hrec⟩ := pull_wait hil hp hx hv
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
  simp only [mbA, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with h | h | h | h | h | h | h | h | h | h
  · left
    obtain ⟨g1, g2, n, g3, hrec⟩ := init_row hil hp h
    obtain ⟨rfl, hev⟩ := own_ hrec
    obtain ⟨h4, h5, h6⟩ := mem_mb.1 (inl (by unfold Exec.fp; rw [hev]; rfl))
    have h7 : ln t = w := by omega
    exact ⟨t, i, n, h4.symm, h7, h, hil, hp, by rw [hev, h4, h7]⟩
  · exact .inr (copy (δ := 0) (p := 1) (q := 0) (by rw [h]; decide) (by rw [h]; decide))
  · exact .inr (arrv (n := 2048) (p := 0) (by rw [h]; decide) (by rw [h]; decide))
  · exact (wait (by rw [h]; decide)).elim
  · exact (wait (by rw [h]; decide)).elim
  · exact .inr (copy (δ := 0) (p := 1) (q := 0) (by rw [h]; decide) (by rw [h]; decide))
  · exact .inr (copy (δ := 2048) (p := 2) (q := 0) (by rw [h]; decide) (by rw [h]; decide))
  · exact .inr (arrv (n := 4096) (p := 0) (by rw [h]; decide) (by rw [h]; decide))
  · exact (wait (by rw [h]; decide)).elim
  · exact (wait (by rw [h]; decide)).elim

/-- **Who reads it**: a turn's waits. -/
theorem pull_reads {N : Nat → Nat} (TN : Totals W N) {a : W.E} {c o w : Nat} (hw : w < 4) (hi : ¬W.H.IsInit a) (hrd : W.H.Reads a) (hnw : ¬W.H.Writes a) (h1 : 205632 + 8 * w ≤ o) (h2 : o < 205632 + 8 * w + 8) (hl : W.H.In a (sm c o)) : Asks W c (205632 + 8 * w) a := by
  have inl : ∀ {fp : List Loc}, W.H.fp a = fp → sm c o ∈ fp := fun h => h ▸ hl
  rcases shut TN shutsA (by decide) (by decide) hl hi (.inl hrd) (by omega) (by omega) with ⟨t, i, hil, hp, hpc, e0, j, y, he0, hroot⟩ | ⟨i0, b, hev, hbw⟩
  swap
  · exfalso
    obtain ⟨t, i, y, g1, g2, g3, g4, g5 | g5⟩ := feeds TN hev hbw (inl (by unfold Exec.fp; rw [hev]))
    · obtain ⟨δ, hx⟩ : ∃ δ, (W.pc t i, δ) ∈ pullOut := by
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
  have wr1 : ∀ {z : Access Loc Empty .thread}, (W.runs t)[i] = ⟨[[.acc z]], []⟩ → z.op.writes = true → False := fun {z} h hz => by
    obtain ⟨rfl, rfl, h4⟩ := only_ev (hr.trans (congrArg some h)) he0
    rcases hroot with rfl | h3
    · refine hnw ?_
      unfold Exec.Writes; rw [he0]
      rcases z with ⟨f, op⟩
      cases op <;> simp [Exec.acc?, he0, Op.writes, Op.mapR] at hz ⊢
    · exact absurd h3 (h4 a)
  have copy : ∀ {δ : Nat}, (W.pc t i, δ) ∈ pullIn → False := fun {δ} hx => by
    obtain ⟨rfl, rfl, -, ls, ld, r, w', u0, u1, g1, g2, g3, g4, g5, g6, g7⟩ := in_events TN hx he0
    rcases hroot with rfl | h3
    · unfold Exec.Reads at hrd; simp [Exec.acc?, he0] at hrd
    obtain ⟨b, hb⟩ := issue_unit h3
    rcases g6 hb with rfl | rfl | rfl
    · obtain ⟨o', -, -, h4⟩ := g3 _ (inl (by unfold Exec.fp; rw [g1]))
      obtain ⟨_, _, _, _, _, h5⟩ := allocLoc_byte h4
      rw [sm_def] at h5; cases h5
    · exact hnw (by unfold Exec.Writes; rw [g2]; simp [Exec.acc?, g2, Op.writes])
    · exact hnw (by unfold Exec.Writes; rw [hb]; simp [Exec.acc?, hb, Op.writes, Access.signal])
  have wait : W.pc t i ∈ pullWait → Asks W c (205632 + 8 * w) a := fun hx => by
    obtain ⟨u0, u1, hrec⟩ := pull_wait hil hp hx hv
    have h242 : 242 ≤ W.pc t i := by simp only [pullWait, List.mem_cons, List.not_mem_nil, or_false] at hx; omega
    rcases hroot with rfl | h3
    · obtain ⟨i1, n, rc, g1, g2, g3⟩ := own_pos he0
      cases g1; rw [hr, hrec] at g2; cases g2
      have fin : ∀ {sem : Strength Rd} {u : Use .thread} {v : Val}, y = .acc ⟨mb t.1 (205632 + 8 * wp t), .read sem u v⟩ → t.1.val = c ∧ wp t = w := fun h => by
        obtain ⟨h4, h5, h6⟩ := mem_mb.1 (inl (by unfold Exec.fp; rw [he0, h]; rfl))
        exact ⟨h4.symm, by omega⟩
      match j, n, g3 with
      | 0, 0, g3 =>
        simp at g3; obtain ⟨h7, h8⟩ := fin g3.symm
        exact ⟨t, i, 0, _, _, _, _, by rw [he0, ← g3, h7, h8], .inl rfl, h242, h7⟩
      | 0, n + 1, g3 => simp at g3
      | 1, 0, g3 =>
        simp at g3; obtain ⟨h7, h8⟩ := fin g3.symm
        exact ⟨t, i, 1, _, _, _, _, by rw [he0, ← g3, h7, h8], .inr ⟨rfl, _, _, rfl⟩, h242, h7⟩
      | 1, n + 1, g3 => simp at g3
      | j + 2, _, g3 => simp at g3
    · exfalso
      obtain ⟨b, hb⟩ := issue_unit h3
      obtain ⟨t', n', u, j', rc', b0, x', g1, g2, g3, -⟩ := unit_pos hb
      rw [he0] at g3; cases g3
      rw [hr, hrec] at g1; cases g1
      simp at g2
  simp only [mbA, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with h | h | h | h | h | h | h | h | h | h
  · obtain ⟨g1, g2, n, g3, hrec⟩ := init_row hil hp h
    exact (wr1 hrec rfl).elim
  · exact (copy (δ := 0) (by rw [h]; decide)).elim
  · obtain ⟨u, hrec⟩ := pull_arr (n := 2048) (by rw [h]; decide) hil hp hv
    exact (wr1 hrec rfl).elim
  · exact wait (by rw [h]; decide)
  · exact wait (by rw [h]; decide)
  · exact (copy (δ := 0) (by rw [h]; decide)).elim
  · exact (copy (δ := 2048) (by rw [h]; decide)).elim
  · obtain ⟨u, hrec⟩ := pull_arr (n := 4096) (by rw [h]; decide) hil hp hv
    exact (wr1 hrec rfl).elim
  · exact wait (by rw [h]; decide)
  · exact wait (by rw [h]; decide)

/-- **The barrier of a warp's place keeps the ring's rules.** -/
theorem pull_rules {N : Nat → Nat} (TN : Totals W N) {c w : Nat} (hw : w < 4) {e : W.E} {t0 : Thread k} {i j : Nat} {y : Ev Loc} (he : W.H.ev e = .own t0 (t0, i) j y) (h242 : 242 ≤ W.pc t0 i) (hc : t0.1.val = c) : ∃ z, Lone W c (205632 + 8 * w) (pullP W c w) z := by
  classical
  obtain ⟨uz, iz, z, n, z1, z2, z3, z4, z5, z6, z7, -⟩ := inited_row he h242 (c := c) (by rw [hc]) hw
  have only : ∀ {u : Thread k} {i : Nat} {z' : W.E} {n' : MbCount}, u.1.val = c → ln u = w → W.pc u i = 135 → i < (W.runs u).length → W.Past u i → W.H.ev z' = .own u (u, i) 0 (.acc ⟨mb c (205632 + 8 * w), .fresh n'⟩) → z' = z := fun h1 h2 h3 h4 h5 h6 => by
    obtain ⟨rfl, rfl⟩ := init_row_once (Fin.ext (h1.trans z1.symm)) (h2.trans z2.symm) h4 h5 h3 z4 z5 z3
    obtain ⟨-, -, n, -, hrec⟩ := init_row z4 z5 z3
    exact own_one (List.getElem?_eq_getElem z4) (by rw [hrec]; rfl) h6 z6
  -- a turn is of one kind
  have kind : ∀ {t u : Thread k} {i j p q a1 a2 p' : Nat} {x1 x2 : Int}, t.1.val = c → wp t = w → u.1.val = c → wp u = w → i < (W.runs t).length → j < (W.runs u).length → W.Past t i → W.Past u j → trn W t i = trn W u j → (W.pc t i, p, a1, x1) ∈ pullSeat → (W.pc u j, p', a2, x2) ∈ pullSeat → p = p' → W.pc t i = W.pc u j := fun {t u i j p q a1 a2 p' x1 x2} h1 h2 h3 h4 h5 h6 h7 h8 h9 s1 s2 hpp => by
    have m : Mate t u := ⟨Fin.ext (h1.trans h3.symm), h2.trans h4.symm⟩
    rcases seat_line s1 with ⟨l1, l2, l3⟩ | ⟨l1, l2, l3⟩ <;> rcases seat_line s2 with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
    · simp only [pullSeat, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at s1 s2 l3 k3; omega
    · exact (one_kind m h5 h6 h7 h8 ⟨l1, l2⟩ ⟨k1, k2⟩ h9).elim
    · exact (one_kind m.symm h6 h5 h8 h7 ⟨k1, k2⟩ ⟨l1, l2⟩ h9.symm).elim
    · simp only [pullSeat, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at s1 s2 l3 k3; omega
  refine ⟨z, { mode := fun m => ⟨_, rfl, ?_, ?_⟩, zev := ⟨uz, iz, n, z6, z7, z1⟩, zfirst := ?_, writes := ?_, reads := ?_, arr := ?_, wait := ?_, unique := ?_, seat := ?_, reuse := ?_, floor := ?_ }⟩
  · split <;> decide
  · split <;> decide
  · intro e' t i' j' y' he' h' hc'
    obtain ⟨u, iu, z', n', g1, g2, g3, g4, g5, g6, g7, b, ib, v', g8, g9, g10, g11⟩ := inited_row he' h' (c := c) (by rw [hc']) hw
    obtain rfl := only g1 g2 g3 g4 g5 g6
    exact ⟨b, ib, v', g8, g10, g11⟩
  · intro a o' hi hwr h1 h2 hl
    rcases pull_writes TN hw hi hwr h1 h2 hl with ⟨t, i, n', g1, g2, g3, g4, g5, g6⟩ | h
    · exact .inl (only g1 g2 g3 g4 g5 g6)
    · exact .inr h
  · intro a o' hi hrd hnw h1 h2 hl
    exact pull_reads TN hw hi hrd hnw h1 h2 hl
  · rintro m p a ⟨t, i, a1, x, i0, h1, h2, h3, h4, h5, hs, hA⟩
    have h242 : 242 ≤ W.pc t i := by rcases seat_line hs with h | h <;> omega
    have hal : (W.pc t i ∈ [438, 457] → Alone W c w m) ∧ (W.pc t i ∈ [700, 716, 727] → ¬Alone W c w m) := by
      refine ⟨fun h => ⟨t, i, h1, h2, h3, h4, ?_, ?_, h5⟩, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
      · rintro h ⟨u, j, g1, g2, g3, g4, g5, g6, g7⟩
        exact one_kind (t := u) (u := t) ⟨Fin.ext (g1.trans h1.symm), g2.trans h2.symm⟩ g3 h3 g4 h4 ⟨g5, g6⟩ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega) (g7.trans h5.symm)
    refine ⟨?_, t, i, a1, x, i0, hA, ?_, h242, h1⟩
    · change p < 1 + (if Alone W c w m then [2048] else [2048, 2048]).length
      by_cases hp2 : p = 2
      · have : W.pc t i ∈ [700, 716, 727] := by
          simp only [pullSeat, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs ⊢; omega
        rw [ite_eq_right (hal.2 this)]; subst hp2; decide
      · have : p ≤ 1 := by simp only [pullSeat, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs; omega
        split <;> simp <;> omega
    · change (Mode.ring 1 (if Alone W c w m then [2048] else [2048, 2048])).upd p = _
      simp only [pullSeat, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs
      rcases hs with ⟨g, rfl, rfl, rfl⟩ | ⟨g, rfl, rfl, rfl⟩ | ⟨g, rfl, rfl, rfl⟩ | ⟨g, rfl, rfl, rfl⟩ | ⟨g, rfl, rfl, rfl⟩
      · rw [ite_eq_left (hal.1 (by rw [g]; decide))]; rfl
      · rw [ite_eq_right (hal.2 (by rw [g]; decide))]; rfl
      · rw [ite_eq_left (hal.1 (by rw [g]; decide))]; rfl
      · rw [ite_eq_right (hal.2 (by rw [g]; decide))]; rfl
      · rw [ite_eq_right (hal.2 (by rw [g]; decide))]; rfl
  · rintro m q ⟨t, i, v, h1, h2, h3, h4, h5, h6⟩
    exact ⟨t, i, v, h6, by simp only [pullWait, List.mem_cons, List.not_mem_nil, or_false] at h4; omega, h1⟩
  · rintro m p a b ⟨t, i, a1, x, i0, h1, h2, h3, h4, h5, hs, hA⟩ ⟨u, j, a2, x2, j0, g1, g2, g3, g4, g5, gs, gA⟩
    have hpc := kind (q := 0) h1 h2 g1 g2 h3 g3 h4 g4 (h5.trans g5.symm) hs gs rfl
    obtain ⟨K, hK⟩ := seat_K hs
    obtain ⟨rfl, rfl⟩ := lone_one ⟨Fin.ext (h1.trans g1.symm), h2.trans g2.symm⟩ hK h3 g3 h4 g4 rfl hpc.symm (h5.trans g5.symm)
    have hax : a1 = a2 ∧ x = x2 := by simp only [pullSeat, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs gs; omega
    obtain ⟨rfl, rfl⟩ := hax
    have hr := List.getElem?_eq_getElem h3
    rcases seat_split hs with ⟨-, n, rfl, hx⟩ | ⟨-, rfl, δ, hx⟩
    · obtain ⟨u, hrec⟩ := pull_arr hx h3 h4 (by obtain ⟨_, _, h⟩ := hA.hit.root; exact valid_ev TN h)
      have hr1 := hr.trans (congrArg some hrec)
      rcases hA with ⟨rfl, v, h6⟩ | ⟨v, h6, -⟩
      · rcases gA with ⟨rfl, v', g6⟩ | ⟨v', g6, -⟩
        · exact own_one hr (by rw [hrec]; rfl) h6 g6
        · cases (only_ev hr1 g6).2.1
      · cases (only_ev hr1 h6).2.1
    · rcases hA with ⟨rfl, v, h6⟩ | ⟨v, h6, h7⟩
      · cases (in_events TN hx h6).2.1
      · rcases gA with ⟨rfl, v', g6⟩ | ⟨v', g6, g7⟩
        · cases (in_events TN hx g6).2.1
        · obtain ⟨-, -, q0, ls, ld, r, w', u0, u1, -, -, -, -, -, -, q7⟩ := in_events TN hx h6
          obtain rfl := q0 g6
          rw [h1, h2] at q7
          have hax0 : a1 = 0 := by simp only [pullIn, pullSeat, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs hx; omega
          subst hax0
          exact q7 h7 g7
  · rintro m p j r a ⟨t, i, a1, x, i0, h1, h2, h3, h4, h5, hs, hA⟩ ⟨u, i', a2, x2, j0, g1, g2, g3, g4, g5, gs, gA⟩
    obtain ⟨rfl, rfl⟩ := hit_one hA.hit gA.hit
    refine ⟨h5.symm.trans g5, ?_⟩
    simp only [pullSeat, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs gs; omega
  · rintro m p a ⟨t, i, a1, x, i0, h1, h2, h3, h4, h5, hs, hA⟩
    have hp0 := hA.plain
    obtain ⟨j', y', hroot⟩ := hA.hit.root
    obtain ⟨q, q1, q2, -⟩ := turn_back TN hroot hp0 (n := m) (by omega)
    rw [h1, h2] at q1
    refine ⟨q, q1, ?_⟩
    rcases hA with ⟨rfl, v, h6⟩ | ⟨v, h6, h7⟩
    · exact q2
    · exact q2.trans (.single (.inl (.inr (.inl (by simp [Exec.issueOf, h7])))))
  · rintro j q ⟨t, i, v, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨r, q1, q2, q3⟩ := turn_back TN h6 (tc_read h6) (n := j) (by omega)
    rw [h1, h2] at q1
    exact ⟨r, q1, q2, q3⟩
end World
end Lachesis.MegaMoe
