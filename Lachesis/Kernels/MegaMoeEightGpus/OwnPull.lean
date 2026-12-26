import Kernels.MegaMoeEightGpus.OwnRow2
import Kernels.MegaMoeEightGpus.OwnPar
import Kernels.MegaMoeEightGpus.OwnFoot
import Kernels.MegaMoeEightGpus.OwnShut
import Kernels.MegaMoeEightGpus.OwnShutT2

/-! # The barrier of a warp's own place for a row

Each turn is a phase: one arrival, which says how many bytes will come, and one copy that brings them. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

theorem chosen753 : soleOk 726 753 = true ∧ straightOk 726 753 = true ∧ together 726 = true ∧ sharedVar (ans 726 0) = true ∧ syncLs [761] = true ∧ flat 753 761 = true ∧ domOk 761 [(762, 778)] = true ∧ together 777 = true := by decide +kernel
/-- The lane that waits goes on to line 760, where all wait for the groups that they started, and to the turn's meeting. -/
theorem p761 : ∀ q < tlen, potOk (tab [(0, 762, 0), (762, 778, 1), (778, 792, 0), (6487, 6492, 0)]) [(761, 1), (777, -1)] q = true := tab_ok (by decide +kernel)
theorem p726b : ∀ q < tlen, potOk (tab [(0, 727, 0), (727, 762, 1), (762, 792, 0), (6487, 6492, 0)]) [(726, 1), (761, -1)] q = true := tab_ok (by decide +kernel)

variable {k : Job} {C : Calls} {W : World k C}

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

/-- **A lane past a turn has heard all that the turn's wait did.** -/
theorem turn_back (TN : ToldAll W) {t : Thread k} {i j n : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (hc : W.H.tcgen05 e = false) (hn : n < trn W t i) :
    ∃ q, (pullP W t.1 (wp t)).wait () (n + 1) q ∧ W.H.Before q e ∧ W.H.BasePath q e := by
  have T := W.way t
  have hi := ev_lt he
  have hp := past_of he
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := chosen753
  obtain ⟨i2, i1, i3, i4⟩ := visit_no hn
  obtain ⟨j1, j2, j3, j4⟩ := T.since_dom a7 (i := i2) (by omega) (by rw [i3]; decide) (by rw [i3]; decide)
  have e1 : trn W t j1 = trn W t i2 := T.cnt_same j2.le fun m m1 m2 hm => by
    rcases Nat.lt_or_eq_of_le m1 with m1 | rfl
    · have g2 := j4 (m + 1) (by omega) m2
      rcases T.goes (i := m) (by omega) with g3 | ⟨g3, -⟩
      · rw [g3] at g2; rcases T.code.cases with ⟨h5, -⟩ | ⟨h5, -⟩ <;> rw [h5] at g2 <;> revert g2 <;> decide
      · rw [hm, turn_ends, List.mem_singleton] at g3
        rw [g3] at g2; revert g2; decide
    · rw [j3] at hm; cases hm
  have h0 : 0 < cnt (W.st t) 726 j1 := by
    have := T.pot p726b (i := j1) (by omega) (a := 1) (by rw [j3]; decide) (by rw [j3]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
  obtain ⟨u, J, b1, b2, b3, b4, b5, b6, b7⟩ := chosen a1 a2 (by decide) (by decide) a3 a4 a5 a6 p726b (β := 1) (by decide) he hc (i' := j1) (by omega) j3 h0
  obtain ⟨u0, u1, hrec⟩ := pull_wait b3 b4 b2 (done_valid TN b3 b5)
  obtain ⟨q, hq⟩ := b5 ((own_of (List.getElem?_eq_getElem b3)).2 (by rw [hrec]; rfl) : ownAt W.X.all u J 1 0 = some _)
  have e2 : trn W u J = n := (b6 777 a8 (.inr (by decide))).trans (e1.trans i4)
  obtain ⟨c1, c2⟩ := b7 hq (tc_read hq)
  refine ⟨q, ⟨u, J, u1, congrArg Fin.val b1.1, b1.2, b3, b2, by rw [e2], ?_⟩, c2 (by simp [Exec.blocks, Exec.acc?, hq, Op.blocks, Op.mapR]) (by simp [Exec.acq, Exec.acc?, hq, Op.acq, Op.mapR]), c1⟩
  rw [hq, e2, b1.1, b1.2]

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
  obtain ⟨t', n', u, j', rc', b0, x', g1, g2, g3, -⟩ := unit_pos hb (.inr ⟨_, _, _, _, he⟩)
  rw [he] at g3; cases g3
  rw [hrec] at g1; cases g1
  simp at g2

/-- An event of a wait's record: its query or its wait, and nothing that it started. -/
theorem wait_ev {t : Thread k} {i j : Nat} {e a : W.E} {y : Ev Loc} {l : List Loc} {b : Bool} {u0 u1 : Val} {s0 s1 : Strength Rd} (hrec : (W.runs t)[i]? = some ⟨[[.acc ⟨l, .read s0 (.test (.parity b)) u0⟩], [.acc ⟨l, .read s1 (.wait (.parity b)) u1⟩]], []⟩) (he : W.H.ev e = .own t (t, i) j y) (hroot : e = a ∨ W.H.issueOf a = some e) :
    e = a ∧ (y = .acc ⟨l, .read s0 (.test (.parity b)) u0⟩ ∨ y = .acc ⟨l, .read s1 (.wait (.parity b)) u1⟩) := by
  obtain ⟨i1, n, rc, h1, h2, h3⟩ := own_pos he
  cases h1
  rw [hrec] at h2; cases h2
  refine ⟨hroot.resolve_right fun h' => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := issue_unit h'
    obtain ⟨t', n', u, j', rc', b0, x', g1, g2, g3, -⟩ := unit_pos hb (.inr ⟨_, _, _, _, he⟩)
    rw [he] at g3; cases g3
    rw [hrec] at g1; cases g1
    simp at g2
  · match j, n, h3 with
    | 0, 0, h3 => left; simpa using h3.symm
    | 0, n + 1, h3 => simp at h3
    | 1, 0, h3 => right; simpa using h3.symm
    | 1, n + 1, h3 => simp at h3
    | j + 2, _, h3 => simp at h3

/-- An event of a record of one event is that event. -/
theorem one_ev {t : Thread k} {i j : Nat} {e a : W.E} {y z : Ev Loc} (hrec : (W.runs t)[i]? = some ⟨[[z]], []⟩) (he : W.H.ev e = .own t (t, i) j y) (hroot : e = a ∨ W.H.issueOf a = some e) : e = a ∧ W.H.ev a = .own t (t, i) 0 z := by
  obtain ⟨rfl, rfl, h4⟩ := only_ev hrec he
  obtain rfl := hroot.resolve_right (h4 a)
  exact ⟨rfl, he⟩

/-- Another rank's row is not in shared memory. -/
theorem bufRun_sm {q o n c o' : Nat} : sm k c o' ∉ bufRun k q o n := fun h => by
  obtain ⟨b, -, h⟩ := List.mem_map.1 h
  rw [sm_def] at h; cases h

/-- **What a use of a warp's barrier is**: the lane that sets it up, a turn's arrival or copy, or a turn's wait. -/
theorem pull_uses (TN : ToldAll W) {a : W.E} {c o w : Nat} (hw : w < 4) (hi : ¬W.H.IsInit a) (hm : W.H.IsMemOp a) (h1 : rowMb w ≤ o) (h2 : o < rowMb w + 8) (hl : W.H.In a (sm k c o)) :
    (∃ (t : Thread k) (i : Nat) (n : MbCount), t.1.val = c ∧ ln t = w ∧ W.pc t i = 135 ∧ i < (W.runs t).length ∧ W.Past t i ∧ W.H.ev a = .own t (t, i) 0 (.acc ⟨mb k c (rowMb w), .fresh n⟩)) ∨ (∃ m p, (pullP W c w).arr () m p a) ∨ Asks W c (rowMb w) a := by
  have hsm : smBytes = 229764 := rfl
  have hin : 229440 ≤ o ∧ o < 229472 := by unfold rowMb at *; omega
  rcases shut TN shutsA (by decide) (by decide) hl hi hm hin.1 hin.2 with ⟨t, i, hil, hp, hpc, e0, j, y, he0, hroot⟩ | ⟨i0, b, hev, hbw⟩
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
  have here : ∀ {w' : Nat}, sm k c o ∈ mb k t.1 (rowMb w') → c = t.1.val ∧ w' = w := fun h => by
    obtain ⟨h4, h5, h6⟩ := mem_mb.1 h
    unfold rowMb at *; exact ⟨h4, by omega⟩
  simp only [mbA, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with h | h | h | h
  · left
    obtain ⟨g1, g2, n, g3, hrec⟩ := init_row hil hp h
    obtain ⟨rfl, hev⟩ := one_ev (hr.trans (congrArg some hrec)) he0 hroot
    obtain ⟨rfl, h7⟩ := here (w' := ln t) ((in_own hev).1 hl)
    exact ⟨t, i, n, rfl, h7, h, hil, hp, by rw [hev, ← h7]; rfl⟩
  · right; left
    obtain ⟨rfl, rfl, -, q, oq, ld, r, w', u0, u1, -, -, -, g1, g2, g4, g5, g6, g7⟩ := in_events TN h he0
    rcases hroot with rfl | h3
    · exfalso; unfold Exec.IsMemOp Exec.Reads Exec.Writes at hm; rw [he0] at hm; simp [Exec.acc?, he0] at hm
    obtain ⟨b, hb⟩ := issue_unit h3
    rcases g6 hb with rfl | rfl | rfl
    · exact (bufRun_sm ((in_unit g1).1 hl)).elim
    · exfalso
      obtain ⟨o', h4, h5, h6⟩ := g4 _ ((in_unit g2).1 hl)
      obtain ⟨-, rfl⟩ := sm_inj h4
      have := pull_warp hil hp (by omega)
      unfold rowAt at h6; omega
    · obtain ⟨rfl, h7⟩ := here ((in_unit hb).1 hl)
      exact ⟨_, 1, t, i, 0, -7168, e0, rfl, h7, hil, hp, rfl, by rw [h]; decide, .inr ⟨_, he0, by rw [hb, h7]⟩⟩
  · right; left
    obtain ⟨u, hrec⟩ := pull_arr hil hp h hv
    obtain ⟨rfl, hev⟩ := one_ev (hr.trans (congrArg some hrec)) he0 hroot
    obtain ⟨rfl, h7⟩ := here ((in_own hev).1 hl)
    exact ⟨_, 0, t, i, 1, 7168, e0, rfl, h7, hil, hp, rfl, by rw [h]; decide, .inl ⟨rfl, u, by rw [hev, h7]⟩⟩
  · right; right
    obtain ⟨u0, u1, hrec⟩ := pull_wait hil hp h hv
    obtain ⟨rfl, hy⟩ := wait_ev (hr.trans (congrArg some hrec)) he0 hroot
    rcases hy with rfl | rfl
    · obtain ⟨rfl, h7⟩ := here ((in_own he0).1 hl)
      exact ⟨t, i, j, _, _, _, _, by rw [he0, h7], .inl rfl, by omega, rfl⟩
    · obtain ⟨rfl, h7⟩ := here ((in_own he0).1 hl)
      exact ⟨t, i, j, _, _, _, _, by rw [he0, h7], .inr ⟨rfl, _, _, rfl⟩, by omega, rfl⟩

theorem _root_.Lachesis.MegaMoeEightGpus.Asks.reads {c o : Nat} {a : W.E} (h : Asks W c o a) : ¬W.H.Writes a := by
  obtain ⟨t, i, j, _, _, _, _, h1, -⟩ := h
  simp [Exec.Writes, Exec.acc?, h1, Op.writes, Op.mapR]

/-- **The barrier of a warp's place keeps the ring's rules.** -/
theorem pull_rules (TN : ToldAll W) {c w : Nat} (hw : w < 4) {e : W.E} {t0 : Thread k} {i j : Nat} {y : Ev Loc} (he : W.H.ev e = .own t0 (t0, i) j y) (h279 : 279 ≤ W.pc t0 i ∧ W.pc t0 i < 6503) (hc : t0.1.val = c) : ∃ z, Lone W c (rowMb w) (pullP W c w) z := by
  obtain ⟨uz, iz, z, n, z1, z2, z3, z4, z5, z6, z7, -⟩ := inited_row he h279 (c := c) (by rw [hc]) hw
  have only : ∀ {u : Thread k} {i : Nat} {z' : W.E} {n' : MbCount}, u.1.val = c → ln u = w → W.pc u i = 135 → i < (W.runs u).length → W.Past u i → W.H.ev z' = .own u (u, i) 0 (.acc ⟨mb k c (rowMb w), .fresh n'⟩) → z' = z := fun h1 h2 h3 h4 h5 h6 => by
    obtain ⟨rfl, rfl⟩ := init_row_once (Fin.ext (h1.trans z1.symm)) (h2.trans z2.symm) h4 h5 h3 z4 z5 z3
    obtain ⟨-, -, n, -, hrec⟩ := init_row z4 z5 z3
    exact own_one (List.getElem?_eq_getElem z4) (by rw [hrec]; rfl) h6 z6
  refine ⟨z, { mode := fun m => ⟨_, rfl, by decide, by decide⟩, zev := ⟨uz, iz, n, z6, z7, z1⟩, zfirst := ?_, writes := ?_, reads := ?_, arr := ?_, wait := ?_, unique := ?_, seat := ?_, reuse := ?_, floor := ?_ }⟩
  · intro e' t i' j' y' he' h' hc'
    obtain ⟨u, iu, z', n', g1, g2, g3, g4, g5, g6, g7, b, ib, v', g8, g9, g10, g11⟩ := inited_row he' h' (c := c) (by rw [hc']) hw
    obtain rfl := only g1 g2 g3 g4 g5 g6
    exact ⟨b, ib, v', g8, g10, g11⟩
  · intro a o' hi hwr h1 h2 hl
    rcases pull_uses TN hw hi (.inr hwr) h1 h2 hl with ⟨t, i, n', g1, g2, g3, g4, g5, g6⟩ | h | h
    · exact .inl (only g1 g2 g3 g4 g5 g6)
    · exact .inr h
    · exact (h.reads hwr).elim
  · intro a o' hi hrd hnw h1 h2 hl
    rcases pull_uses TN hw hi (.inl hrd) h1 h2 hl with ⟨t, i, n', g1, g2, g3, g4, g5, g6⟩ | ⟨m, p, t, i, a1, x, i0, -, -, -, -, -, -, hA⟩ | h
    · exact (hnw (by simp [Exec.Writes, Exec.acc?, g6, Op.writes, Op.mapR])).elim
    · refine (hnw ?_).elim
      rcases hA with ⟨rfl, v, h6⟩ | ⟨v, h6, h7⟩
      · simp [Exec.Writes, Exec.acc?, h6, Op.writes, Op.mapR]
      · simp [Exec.Writes, Exec.acc?, h7, Op.writes, Access.signal]
    · exact h
  · rintro m p a ⟨t, i, a1, x, i0, h1, h2, h3, h4, h5, hs, hA⟩
    rcases pullSeat_is hs with ⟨g, rfl, rfl, rfl⟩ | ⟨g, rfl, rfl, rfl⟩
    · exact ⟨show 0 < 1 + [7168].length by decide, t, i, _, _, i0, hA, rfl, by omega, h1⟩
    · exact ⟨show 1 < 1 + [7168].length by decide, t, i, _, _, i0, hA, rfl, by omega, h1⟩
  · rintro m q ⟨t, i, v, h1, h2, h3, h4, h5, h6⟩
    exact ⟨t, i, v, h6, by omega, h1⟩
  · rintro m p a b ⟨t, i, a1, x, i0, h1, h2, h3, h4, h5, hs, hA⟩ ⟨u, j, a2, x2, j0, g1, g2, g3, g4, g5, gs, gA⟩
    have hmt : Mate t u := ⟨Fin.ext (h1.trans g1.symm), h2.trans g2.symm⟩
    have hr := List.getElem?_eq_getElem h3
    rcases pullSeat_is hs with ⟨g, rfl, rfl, rfl⟩ | ⟨g, rfl, rfl, rfl⟩ <;> rcases pullSeat_is gs with ⟨g', q1, rfl, rfl⟩ | ⟨g', q1, rfl, rfl⟩ <;> cases q1
    · obtain ⟨rfl, rfl⟩ := lone_one hmt (.tail _ (.head _)) h3 g3 h4 g4 g g' (h5.trans g5.symm)
      obtain ⟨u, hrec⟩ := pull_arr h3 h4 g (by obtain ⟨_, _, h⟩ := hA.hit.root; exact valid_ev TN h)
      have hr1 := hr.trans (congrArg some hrec)
      rcases hA with ⟨rfl, v, h6⟩ | ⟨v, h6, -⟩
      · rcases gA with ⟨rfl, v', g6⟩ | ⟨v', g6, -⟩
        · exact own_one hr (by rw [hrec]; rfl) h6 g6
        · cases (only_ev hr1 g6).2.1
      · cases (only_ev hr1 h6).2.1
    · obtain ⟨rfl, rfl⟩ := lone_one hmt (.head _) h3 g3 h4 g4 g g' (h5.trans g5.symm)
      rcases hA with ⟨rfl, v, h6⟩ | ⟨v, h6, h7⟩
      · cases (in_events TN g h6).2.1
      · rcases gA with ⟨rfl, v', g6⟩ | ⟨v', g6, g7⟩
        · cases (in_events TN g g6).2.1
        · obtain ⟨-, -, q0, q, oq, ld, r, w', u0, u1, -, -, -, -, -, -, -, -, q7⟩ := in_events TN g h6
          obtain rfl := q0 g6
          rw [h1, h2] at q7
          exact q7 h7 g7
  · rintro m p j r a ⟨t, i, a1, x, i0, h1, h2, h3, h4, h5, hs, hA⟩ ⟨u, i', a2, x2, j0, g1, g2, g3, g4, g5, gs, gA⟩
    obtain ⟨rfl, rfl⟩ := hit_one hA.hit gA.hit
    refine ⟨h5.symm.trans g5, ?_⟩
    rcases pullSeat_is hs with ⟨g, rfl, -⟩ | ⟨g, rfl, -⟩ <;> rcases pullSeat_is gs with ⟨g', rfl, -⟩ | ⟨g', rfl, -⟩ <;> first | rfl | (rw [g] at g'; cases g')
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
end Lachesis.MegaMoeEightGpus
