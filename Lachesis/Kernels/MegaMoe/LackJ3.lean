import Kernels.MegaMoe.LackJ2
import Kernels.MegaMoe.Places

/-! # The pair's scheduler tells a letter to both blocks, or to none -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
variable {N : Nat → Nat}

/-- **Whoever has done a meeting has heard each mate come to it.** -/
theorem mate_there {t u : Thread k} (hm : Mate t u) {b : Nat} (hb : b < (W.runs t).length) (hp : W.Past t (b + 1)) (hk : (line (W.pc t b)).2.mask.isSome) :
    ∃ (i j j' : Nat) (a q : W.E) (l : Loc) (s : Strength (Rd × Wr)) (s' : Strength Rd) (v x : Val), i < (W.runs u).length ∧ W.Past u i ∧ W.H.ev a = .own u (u, i) j (.acc ⟨[l], .rmw s .rendezvousArrive none v⟩) ∧ W.H.ev q = .own t (t, b) j' (.acc ⟨[l], .read s' (.wait (.reached 32)) x⟩) ∧ W.H.Before a q ∧
      W.pc u i = W.pc t b ∧ Tog (W.st t) (W.st u) (W.ρ t) (W.ρ u) b i := by
  have hpb := hp.mono (Nat.le_succ b)
  have hr := List.getElem?_eq_getElem hb
  have hf := W.all_good hr hk (hp b (Nat.lt_succ_self b)) hpb
  have hv := prem_valid W hr hk hpb (W.clean hpb)
  have Nx := W.nx hr
  have h4 := List.all_eq_true.1 meet_forms _ (List.mem_range.2 Nx.lt)
  obtain ⟨g, i0, hl⟩ : ∃ g i0, line (W.st t b).pc = (g, i0) := ⟨_, _, rfl⟩
  have h3 := hk
  rw [show line (W.pc t b) = _ from hl] at h3
  rw [hl] at h4
  simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at h4
  obtain ⟨⟨h5, h6⟩, -⟩ := h4.resolve_left (by intro h; rw [h] at h3; cases h3)
  subst h6
  obtain ⟨pre, x, ord, told, rest, h7, -⟩ := Nx.shape hl h3 h5 hv hf
  obtain ⟨q, hq⟩ := hp b (Nat.lt_succ_self b) (k' := pre.length + 1) (j := 0) ((own_of hr).2 (by
    rw [h7, List.append_assoc, List.getElem?_append_right (Nat.le_succ _), show pre.length.succ - pre.length = 1 by omega]; rfl))
  rw [W.set.peers, meet_word] at hq
  obtain ⟨z, hz, hrf, a, ⟨i, k', s1, u1, ha, j, o, ins, hme⟩, hco⟩ := World.has_joined hq (u := u) (congrArg Fin.val hm.1).symm hm.2.symm
  have hi : i < (W.runs u).length := by obtain ⟨_, _, _, e, hr', -⟩ := own_pos ha; cases e; exact (List.getElem?_eq_some_iff.1 hr').1
  have hpu := past_of ha
  have hr' := List.getElem?_eq_getElem hi
  obtain ⟨m1, m2, -⟩ := meets_at hr' ⟨k', j, (own_of hr').1 hme⟩
  injection m2 with _ _ _ m2
  obtain ⟨⟨hT, hpc⟩, -⟩ := (prem W).meet hm hb hi hpb hpu (W.clean hpb) (W.clean hpu) hk m1 trivial m2
  have hC := W.met_counted t.1 (wp t) (W.st t b).meets
  let A := (Exec.Counted.finite W.he (.meet t.1 (wp t) full (W.st t b).meets)).toFinset
  have hA : ∀ a, a ∈ A ↔ W.H.Arrival (.meet t.1 (wp t) full (W.st t b).meets) a := by simp [A]
  obtain ⟨hbf, -⟩ := Counted.hear W.ha hC hA hq ⟨_, _, _, _, _, ha⟩ hz hrf hco
  exact ⟨i, k', _, a, q, _, _, _, _, _, hi, hpu, ha, hq, hbf, hpc.symm, hT⟩

theorem fill_told {c n : Nat} {u : Thread k} {iu : Nat} (h1 : iu < (W.runs u).length) (h2 : W.Past u iu) (h3 : ld u.1 + ln u = c) (h4 : u.1.val = ld c) (h5 : wp u = 7) (h6 : cnt (W.st u) 1270 iu = n + 1) (h : W.pc u iu = 2689 ∨ W.pc u iu = 2711) : ∃ y, Told8 W c n 0 y u iu := by
  rcases h with h | h
  · exact ⟨_, h1, h2, h3, h4, h5, h6, .inl ⟨h, _, rfl, rfl⟩⟩
  · exact ⟨_, h1, h2, h3, h4, h5, h6, .inr ⟨h, rfl⟩⟩

/-- **Whose mate has come to a round's end, and who halts at a wait for others, has come to it too.** -/
theorem halts_end (S : W.Stopped) {t u : Thread k} (hm : Mate t u) (hw : wp t = 7 ∧ rk t = 0) {J n i j : Nat} {a : Access Loc Empty .thread} (hJ : J < (W.runs t).length) (hp : W.Past t J) (hpc : W.pc t J = 2678) (hc : cnt (W.st t) 1270 J = n + 1) (h : W.Halts u i j a) (hno : ¬W.AtMeet u i a) : n < cnt (W.st u) 2678 i := by
  have TN := W.told_lanes
  have hu : wp u = 7 ∧ rk u = 0 := ⟨hm.2.symm.trans hw.1, by have := hw.2; unfold rk at this ⊢; rw [← hm.1]; exact this⟩
  -- the round's shuffle, that all have come to
  obtain ⟨s, g, T, hs, g1, g2, g3, -⟩ : ∃ s g T, s ∈ shufL ∧ W.Got t g s T J := by
    obtain ⟨j0, rfl⟩ : ∃ j0, J = j0 + 1 := by
      cases J with
      | zero => have := (W.way t).pc0.symm.trans hpc; omega
      | succ j => exact ⟨j, rfl⟩
    rcases out TN (show j0 < (W.runs t).length by omega) hp hpc with ⟨s, g, T, hW, -⟩ | ⟨⟨-, -, g, T, hG, -⟩, -⟩
    · exact ⟨s, g, T, hW.1, hW.2.1⟩
    · exact ⟨2592, g, T, by simp [shufL], hG⟩
  have hmk : (line (W.pc t g)).2.mask.isSome := by rw [g2]; have := List.all_eq_true.1 ans_shared _ hs; rw [Bool.and_eq_true] at this; exact this.2
  obtain ⟨i0, j1, _, e, _, _, _, _, _, _, h1, -, h3, -, -, h4, hT⟩ := mate_there hm (g1.trans hJ) (hp.mono g1) hmk
  have hcu : cnt (W.st u) 1270 i0 = n + 1 := by rw [← hT.cnt 1270 join2678.2.2, g3, hc]
  have hwt := (h.wait hno).1
  have hi0 : i0 < i := by
    rcases h.last h3 with h5 | ⟨rfl, -⟩
    · exact h5
    · exfalso
      have := List.all_eq_true.1 ends_wait.2 _ hs
      rw [h4, g2] at hwt; rw [hwt] at this; cases this
  have hge := (W.way u).cnt_mono (K := 1270) hi0.le
  rw [hcu] at hge
  have h24 := role h.lt h.past (by
    by_contra hlt
    have := (W.way u).pot sched0 h.lt.le ((W.way u).pc_lt h.lt) (a := 0) (by
      have : ∀ p < 24, tab [(0, 248, 0), (1170, 1172, 0), (1184, 1188, 0), (1189, 1264, 0)] p = some 0 := by decide
      exact this _ (Nat.lt_of_not_le hlt))
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega)
  rw [hu.1, hu.2] at h24
  have h5 := List.all_eq_true.1 sched_waits _ (List.mem_range.2 ((W.way u).pc_lt h.lt))
  rw [show (W.st u i).pc = W.pc u i from rfl, hwt, show (roleAt (W.pc u i)).testBit 14 = true from h24] at h5
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq] at h5
  have zero : ∀ p, W.pc u i = p → tab [(0, 248, 0), (1170, 1172, 0), (1184, 1188, 0), (1189, 1264, 0)] p = some 0 → False := fun p h6 h7 => by
    have := (W.way u).pot sched0 h.lt.le ((W.way u).pc_lt h.lt) (a := 0) (by rw [show (W.st u i).pc = p from h6]; exact h7)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
  have tabv : ∀ {p : Nat} {a : Int}, W.pc u i = p → tab [(0, 248, 0), (1170, 1172, 0), (1184, 1188, 0), (1189, 1271, 0), (1271, 1367, 1), (2580, 2679, 1), (2679, 2731, 0)] p = some a → (cnt (W.st u) 1270 i : Int) - cnt (W.st u) 2678 i = a := fun {p a} h6 h7 => by
    have := (W.way u).pot ends_tab h.lt.le ((W.way u).pc_lt h.lt) (a := a) (by rw [show (W.st u i).pc = p from h6]; exact h7)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
  rcases h5 with h5 | h5 | h5 | h5 | h5 | h5 | h5 | h5
  · exact (zero _ h5 rfl).elim
  · exact (zero _ h5 rfl).elim
  · exact (zero _ h5 rfl).elim
  · have := tabv h5 rfl; omega
  all_goals first
    | (have := tabv h5 (a := 0) rfl; omega)
    | skip
  · have := tabv h5 (a := 1) rfl
    rcases Nat.lt_or_eq_of_le hge with h6 | h6
    · omega
    · exact (gate_shut S ⟨hm.1.symm, hm.2.symm⟩ hu h (.inl h5) hJ.le hp hpc (by rw [← h6, hc])).elim
  · have := tabv h5 (a := 1) rfl
    rcases Nat.lt_or_eq_of_le hge with h6 | h6
    · omega
    · exact (gate_shut S ⟨hm.1.symm, hm.2.symm⟩ hu h (.inr h5) hJ.le hp hpc (by rw [← h6, hc])).elim

/-- And so has who has left. -/
theorem left_end' {t u : Thread k} (hm : Mate t u) (hw : wp t = 7 ∧ rk t = 0) {J n : Nat} (hJ : J < (W.runs t).length) (hp : W.Past t J) (hpc : W.pc t J = 2678) (hc : cnt (W.st t) 1270 J = n + 1) (h : W.Past u (W.runs u).length) (hl : W.pc u (W.runs u).length = len) : n < cnt (W.st u) 2678 (W.runs u).length := by
  have TN := W.told_lanes
  have T := W.way u
  have hu : wp u = 7 ∧ rk u = 0 := ⟨hm.2.symm.trans hw.1, by have := hw.2; unfold rk at this ⊢; rw [← hm.1]; exact this⟩
  obtain ⟨m, m1, m2, -⟩ := T.nth (left_by told_all_right h hl)
  have m2 : W.pc u m = 5923 := m2
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
    cases m with
    | zero => have := T.pc0.symm.trans m2; omega
    | succ m => exact ⟨m, rfl⟩
  have h1 := came_role (t := u) (i := m) (by omega) (h.mono m1.le) (by rw [m2]; decide)
  rw [hu.1, hu.2, m2, ends_dom.2.1, List.mem_singleton] at h1
  obtain ⟨m0, m3, m4, -⟩ := T.at_ (q := 2729) (i := m) (by omega) h1 (by decide) (by rw [ends_dom.2.2.1]; decide) (by decide)
  obtain ⟨J', j1, j2, j3, j4, hL⟩ := left_end TN hu.2 m4 (h.mono (by omega)) m3
  obtain ⟨n', hn'⟩ : ∃ n', cnt (W.st u) 1270 J' = n' + 1 := by
    have h4 := T.pot ends_tab (show J' ≤ _ by omega) (T.pc_lt (by omega)) (a := 1) (by rw [show (W.st u J').pc = 2678 from j2]; rfl)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h4
    exact ⟨cnt (W.st u) 1270 J' - 1, by omega⟩
  have h2 := visit_end (show J' < (W.runs u).length by omega) le_rfl j2 hn'
  by_contra hlt
  obtain ⟨K, s, g, T0, k1, k2, k3, k4, hW⟩ := closed_round TN hJ.le hp (m := n' + 1) (by omega) (by rw [hc]; omega)
  obtain ⟨g', hW'⟩ := mates_got TN hm hW.1 hW.2.1 hW.2.2.1 (k1.trans hJ).le k3 (show J' ≤ (W.runs u).length by omega) j3 j2 (by rw [k4, hn'])
  have := hW'.2.2.2.2.1
  rw [hL.2.1] at this; cases this

/-- **In a run that has stopped for good, a round's end that one lane has come to is told to both blocks.** -/
theorem comes (S : W.Stopped) {t : Thread k} (hw : wp t = 7 ∧ rk t = 0) {J n : Nat} (hJ : J < (W.runs t).length) (hp : W.Past t J) (hpc : W.pc t J = 2678) (hc : cnt (W.st t) 1270 J = n + 1) {c : Nat} (hcc : ld c = t.1.val) : ∃ y, Posted W c n 0 y := by
  obtain ⟨u, u1, u2, u3⟩ := W.thread t.1.val 7 (c % 2) (W.set.cta t) (by decide) (by omega)
  have hm : Mate t u := ⟨Fin.ext u1.symm, hw.1.trans u2.symm⟩
  have hu : wp u = 7 ∧ rk u = 0 := ⟨u2, by have := hw.2; unfold rk at this ⊢; rw [u1]; exact this⟩
  obtain ⟨F, f1, f2, f3, f4⟩ : ∃ F ≤ (W.runs u).length, W.Past u F ∧ n < cnt (W.st u) 2678 F ∧ ¬(2679 ≤ W.pc u F ∧ W.pc u F < 2692 ∨ 2700 ≤ W.pc u F ∧ W.pc u F < 2712) := by
    rcases S.stands u with ⟨h1, h2⟩ | ⟨i, j, a, h⟩
    · exact ⟨_, le_rfl, h1, left_end' hm hw hJ hp hpc hc h1 h2, by rw [h2]; decide⟩
    · refine ⟨i, h.lt.le, h.past, ?_, ?_⟩
      · by_cases hat : W.AtMeet u i a
        · obtain ⟨v, iv, jv, av, g1, g2, g3, g4⟩ := mate_halts S told_all_right _ h hat rfl
          exact (halts_end S ⟨hm.1.trans g1.1, hm.2.trans g1.2⟩ hw hJ hp hpc hc g2 g3).trans_le (g4 2678 join2678.2.1)
        · exact halts_end S hm hw hJ hp hpc hc h hat
      · have h1 : (waitK (line (W.pc u i)).2 || (line (W.pc u i)).2.mask.isSome) = true := by
          by_cases hat : W.AtMeet u i a
          · rw [(h.met hat).1, Bool.or_true]
          · rw [(h.wait hat).1, Bool.true_or]
        have h2 := List.all_eq_true.1 ends_wait.1 _ (List.mem_range.2 ((W.way u).pc_lt h.lt))
        rw [show (W.st u i).pc = W.pc u i from rfl, h1] at h2
        simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff, ble_dec, blt_dec, decide_eq_false_iff_not] at h2
        omega
  obtain ⟨J', j1, j2, -, j4⟩ := end_visit f1 f2 f3
  obtain ⟨iu, -, -, -, y, hT⟩ := goes_post W.told_lanes hu.1 hu.2 (by omega) j1 f1 f2 j2 j4 f4
  have : u.1.val + ln u = c := by rw [u1, u3, ← hcc]; unfold ld; omega
  rw [this] at hT
  exact ⟨y, u, iu, hT⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.comes
