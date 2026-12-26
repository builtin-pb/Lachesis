import Kernels.MegaMoe.RestD

/-! # What a run that has ended has cleared: the table of rows

A warp of blocks 1 to 4 clears the rows of one expert, each lane every 32nd: eight at a time, then four, two and one. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u : Thread k} {i j : Nat}

/-- How often a lane of a warp that clears a table of rows has been at line 1024, by its line. -/
def r1024 : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 245, 0), (246, 580, 0), (580, 616, 1), (616, 1025, 0), (1025, 1170, 1), (5923, 5924, 1), (5924, 5929, 0)]
/-- The stores, each with its register. -/
def rowR : List (Nat × Nat) := [(1043, 781), (1047, 784), (1051, 787), (1055, 790), (1059, 793), (1063, 796), (1067, 799), (1071, 802), (1086, 809), (1090, 812), (1094, 815), (1098, 818), (1107, 823), (1111, 826), (1120, 832)]
theorem row_lines : ∀ x ∈ rowR, line x.1 = (none, .st .weak (.sp .global) 4 (.disp x.2 64 21140224) [.imm 0]) ∧ ((rd (bankAt x.1) (.disp x.2 64 21140224)).any fun t => sameT (strip t) (rowT x.1)) = true ∧ tab dayT x.1 = some 2 ∧ 1021 ≤ x.1 ∧ x.1 < 1121 := by decide +kernel
theorem row_flat : domOk 1020 [(1021, 1125)] = true ∧ flatOn 1025 9 = true ∧ flatOn 1035 5 = true ∧ flatOn 1040 36 = true ∧ flatOn 1077 2 = true ∧ flatOn 1080 2 = true ∧ flatOn 1083 18 = true ∧ flatOn 1102 1 = true ∧ flatOn 1104 12 = true ∧ flatOn 1117 4 = true := by decide +kernel

namespace World
/-- **What a poll for a total before its clearing reads**: the expert's rows, and the mark that they are told. -/
theorem total_read {r : W.E} {e n : Nat} {c : Cond} (he : e < 16) (h1 : W.H.ev r = .own t (t, i) j (.acc ⟨gl k (bufA k + 17152 + 8 * e) 8, .read (.strong .relaxed .sys) (.wait c) (.num n)⟩)) (big : ¬n % 2 ^ 64 < 4294967296 % 2 ^ 64) : n = 4294967296 + rowsOf C (rows k) e := by
  obtain ⟨-, h64, h16⟩ := buf_room W
  obtain ⟨f1, f2, f3⟩ := read_facts h1
  have hin : ∀ l, W.H.In r l ↔ l ∈ gl k (bufA k + 17152 + 8 * e) 8 := fun l => by unfold Exec.In; rw [f1]
  have src : ∀ {w l}, W.H.rf w l r → W.H.IsInit w ∨ ∃ (u : Thread k) (j j' : Nat), W.H.ev w = .own u (u, j) j' (.acc ⟨gl k (bufA k + 17152 + 8 * e) 8, .write (.strong .relaxed .sys) (4294967296 + rowsOf C (rows k) e)⟩) := fun {w l} hrf => by
    obtain ⟨hw, -, hl, hl'⟩ := W.ha.wf.rf_wf _ _ _ hrf
    by_cases hiw : W.H.IsInit w
    · exact .inl hiw
    right
    obtain ⟨j2, k1, k2⟩ := mem_gl ((hin l).1 hl')
    have k2' : k.allocLoc 1 (bufA k + (17152 + 8 * e + j2)) = some l := by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact k2
    obtain ⟨u, j, j', x, rc, g1, g2, g3, g4, g5, g6 | ⟨y, g6, g7, g8, g9⟩ | ⟨-, g6, -⟩⟩ := writer hl hiw hw k2' (by omega)
    · obtain ⟨st, k3, k4⟩ := g5
      obtain ⟨w', a', x', hln⟩ := zero_form ((W.way u).pc_lt (List.getElem?_eq_some_iff.1 g2).1) g6.1
      obtain ⟨-, y', -, -, -, -, k5⟩ := one_write W g2 g3 hln k3 k4
      obtain ⟨_, _, _, vz, oz, q1, -, -, -, -, q2⟩ := users k2' (s := 8) (.inl ⟨by omega, by omega, rfl⟩) hl hiw (.inr hw)
      obtain ⟨_, _, _, vr, op, p1, -, -, -, -, p2⟩ := users k2' (s := 8) (.inl ⟨by omega, by omega, rfl⟩) hl' (not_init_own h1) (.inl f2)
      have p3 : Op.read (.strong .relaxed .sys) (.wait c) (.num n) = op := by
        have h := h1.symm.trans p1
        injection h with _ _ _ h; injection h with h; injection h
      have q3 : x.op = oz := by
        have h := g1.symm.trans q1
        injection h with _ _ _ h; injection h with h; rw [h]
      rw [k5] at q3
      subst p3 q3
      rcases p2 with ⟨p2, -⟩ | ⟨-, p2⟩
      · cases p2
      rcases q2 with ⟨q2, q4⟩ | ⟨q2, -⟩
      · rw [q2] at q1; exact (W.ha.not_cause_rf hrf (p2 q1 q4 hl)).elim
      · cases q2
    · have hy := (by decide : ∀ x ∈ putL, x.2.2 ≤ 17152 ∨ 17280 ≤ x.2.1 ∨ x.1 = 304) y g6
      obtain ⟨g7', rfl⟩ := put304 W g1 g2 g3 g5 (by omega)
      have : l ∈ gl k (bufA k + 17152 + 8 * u.2.val) 8 := by simp only [Exec.In, Exec.fp, g1] at hl; exact hl
      obtain ⟨j3, k3, k4⟩ := mem_gl this
      have := KLaunch.allocLoc_inj k2 k4
      obtain he : u.2.val = e := by omega
      rw [he] at g1
      exact ⟨u, j, j', g1⟩
    · omega
  rcases one_source W.ha f2 (fun {w l} hrf => (src hrf).imp_right fun ⟨u, j, j', g1⟩ => ⟨.inl (.of_acc h1 g1 (.inr ⟨by simp [ScopeIncludes, scope?, acc?, h1, Op.scope?, Op.mapR], by simp [ScopeIncludes, scope?, acc?, g1, Op.scope?, Op.mapR]⟩)), fun l' hl' => by simp only [Exec.In, Exec.fp, g1]; exact (hin l').1 hl'⟩) with h0 | ⟨w, hwi, hw⟩
  · exfalso
    have hf : W.H.fp r = exw k 17152 e := f1
    have := fresh_word W (o := 17152) (e := e) (by omega) f2 hf h0
    rw [f3] at this; cases this; exact big (by decide)
  · obtain ⟨-, k2⟩ := gl_at W (v := bufA k + 17152 + 8 * e) (w := 8) (by omega) (by omega)
    obtain ⟨l0, k3, -⟩ := k2 0 (by decide)
    obtain ⟨u, j, j', g1⟩ := (src (hw l0 ((hin l0).2 (List.mem_of_getElem? k3)))).resolve_left hwi
    have hN : rowsOf C (rows k) e ≤ 17280 := rows_le W
    have hwv : W.H.wv w = .num (4294967296 + rowsOf C (rows k) e) := by simp [Exec.wv, g1, Exec.acc?, Op.mapR]
    have hrv : W.H.rv r = W.H.wv w := W.ha.rv_eq f2 hw (by rw [f1]; simp only [Exec.fp, g1, Ev.fp]) (.inr ⟨_, 8, hwv, fun l hl => exw_bits W l (by rw [f1] at hl; exact hl), ?_⟩)
    · rw [f3, hwv] at hrv; exact Val.num.inj hrv
    · rw [f1, (gl_at W (v := bufA k + 17152 + 8 * e) (w := 8) (by omega) (by omega)).1, show 2 ^ (8 * 8) = 2 ^ 64 by rfl]; omega

/-- **A lane that clears a table of rows knows how many there are.** -/
theorem told_rows (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 1021 ≤ W.pc t i ∧ W.pc t i < 1125) : W.ρ t i 8260 % 2 ^ 32 = rowsOf C (rows k) (4 * t.1.val + wp t - 4) := by
  have T := W.way t
  obtain ⟨-, h64, h16⟩ := buf_room W
  obtain ⟨m, h1, h2, h3⟩ := T.since_dom row_flat.1 hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h) (T.pc_lt hi)
  have h2 : W.pc t m = 1020 := h2
  have hm : m < (W.runs t).length := by omega
  have hpm : W.Past t (m + 1) := hp.mono h1
  obtain ⟨a1, a2, a3⟩ := at1020 hm (hpm.mono (Nat.le_succ m)) h2
  obtain ⟨e, he⟩ : ∃ e, e = 4 * t.1.val + wp t - 4 := ⟨_, rfl⟩
  rw [← he] at a3 ⊢
  have hl : line (W.pc t m) = _ := (congrArg line h2).trans adr1020.1
  obtain ⟨r, n, c, g1, g2, g3⟩ := spin_head hm hpm hl (by decide) a3 (by omega) (by omega) (by omega) (by decide) (spin_valid hm hl (by omega) ⟨_, a3, by omega, by omega, by omega, by decide⟩)
  have hn := total_read (by omega) g1 fun h => by rw [op_lt, ite_eq_left h] at g2; cases g2
  have hN : rowsOf C (rows k) e ≤ 17280 := rows_le W
  rw [show (8260 : Nat) = ans 1020 0 from rfl, T.hold_ans (K := 1020) (k := 0) (i := m + 1) (by decide) (by decide) h1 hi.le fun q h4 h5 h6 => by
    have := h3 q h4 h5.le
    rw [h6] at this; revert this; decide, ans_is W hm (by decide) (by rw [h2]; decide), h2, adr1020.1]
  change ((W.st t (m + 1)).regs 760).getD 0 % 2 ^ 32 = _
  rw [g3, Option.getD_some, hn, show 8 * 8 = 64 by rfl]; omega
end World
end Lachesis.MegaMoe
