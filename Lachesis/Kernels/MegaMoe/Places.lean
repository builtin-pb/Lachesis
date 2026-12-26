import Kernels.MegaMoe.Places9

/-! # The rows in the pool -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- **No place is filled twice.** -/
theorem place_once {t u : Thread k} {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t i) (hq : W.Past u j) (h1 : W.pc t i = 573 ∨ W.pc t i = 845) (h2 : W.pc u j = 573 ∨ W.pc u j = 845) (h : place W t i = place W u j) : t = u ∧ i = j :=
  place_once' (told_lanes W) hi hj hp hq h1 h2 h
/-- **Whoever has waited for a block of rows has heard of each of its rows**: `r` rows in block `b`, and the wait at line 1437 in the round after round `n`. -/
theorem rows_heard {t : Thread k} {i n b r x : Nat} {q : W.E} {fp : List Loc} {sm : Strength Rd} {c : Cond} {v : Val} (hq : W.H.ev q = .own t (t, i) 1 (.acc ⟨fp, .read sm (.wait c) v⟩)) (hpc : W.pc t i = 1437) (hn : rnd W t i = n + 1) (hb : Posted W t.1 n 4 b) (hr : Posted W t.1 n 5 r) (hx : x < r) :
    ∃ (u : Thread k) (iu j : Nat) (a : W.E) (y : Ev Loc), (W.pc u iu = 573 ∨ W.pc u iu = 845) ∧ place W u iu = 240 * b + x ∧ W.H.ev a = .own u (u, iu) j y ∧ W.H.Before a q ∧ W.H.BasePath a q := by
  obtain ⟨-, -, u, iu, a, y, h1, h2, h3, -, h4⟩ := rows_heard' (told_lanes W) hq hpc hn hb hr hx
  exact ⟨u, iu, 0, a, _, h1, h2, h3, h4⟩
/-- **A poll for an expert's total, or for a word of the table of rows, is over before anything past the farewell.** -/
theorem polls_over {e1 e2 : W.E} {u t : Thread k} {i1 i2 j1 j2 : Nat} {y1 y2 : Ev Loc} (h1 : W.H.ev e1 = .own u (u, i1) j1 y1) (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (hp : W.pc u i1 = 627 ∨ W.pc u i1 = 663) (ht : Aft W t i2) (c2 : W.H.tcgen05 e2 = false) : W.H.BasePath e1 e2 :=
  polls_over' (told_lanes W) h1 h2 hp ht (by
    rcases hp with h | h
    · exact spin_ordinary h1 ((congrArg line h).trans line627)
    · exact spin_ordinary h1 ((congrArg line h).trans lines_row.2.2.2.2.2)) c2

/-- So does whoever waits for a total among the pulls. -/
theorem told_whole (W : World k d C) : Whole W (rowsOf C (rows k)) := by
  intro t i hi hp hpc h15
  have hpi := hp.mono (Nat.le_succ i)
  obtain ⟨-, h64, h16⟩ := buf_room W
  have Nx := W.nx (List.getElem?_eq_getElem hi)
  have hva := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .disp 464 64 0) (by rw [show (W.st t i).pc = 627 from hpc]; exact adr627)
  have hadr : (Term.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.var 105632) (.lit 8))) (.lit 17152)) 64 0).eval (W.ρ t i) = bufA k + 17152 + 8 * W.ρ t i 105632 := by
    have hb := buf hi.le hpi (by omega) (by rw [hpc]; decide)
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, hb, op_wide32, op_add]
    exact word_num (by omega) h64
  rw [hadr] at hva
  generalize W.ρ t i 105632 = e at *
  have hl : line (W.pc t i) = _ := (congrArg line hpc).trans line627
  have hvalid := spin_valid hi hl (by omega) ⟨_, hva, by omega, by omega, by omega, by decide⟩
  obtain ⟨r, n, c, h1, h2, h3⟩ := spin_head hi hp hl (by decide) hva (by omega) (by omega) (by omega) (by decide) hvalid
  obtain ⟨f1, f2, f3⟩ := read_facts h1
  have hin : ∀ l, W.H.In r l ↔ l ∈ gl k (bufA k + 17152 + 8 * e) 8 := fun l => by unfold Exec.In; rw [f1]
  -- who wrote it: line 304 for this expert, or the host
  have src : ∀ {w l}, W.H.rf w l r → W.H.IsInit w ∨ ∃ (u : Thread k) (j j' : Nat), W.H.ev w = .own u (u, j) j' (.acc ⟨gl k (bufA k + 17152 + 8 * e) 8, .write (.strong .relaxed .sys) (4294967296 + rowsOf C (rows k) e)⟩) := fun {w l} hrf => by
    obtain ⟨hw, -, hl, hl'⟩ := W.ha.wf.rf_wf _ _ _ hrf
    by_cases hiw : W.H.IsInit w
    · exact .inl hiw
    right
    obtain ⟨j2, k1, k2⟩ := mem_gl ((hin l).1 hl')
    obtain ⟨u, j, j', x, rc, g1, g2, g3, g4, g5, g6 | ⟨y, g6, g7, g8, g9⟩ | ⟨-, g6, -⟩⟩ := writer (o := 17152 + 8 * e + j2) hl hiw hw (by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact k2) (by omega)
    · obtain ⟨st, k3, k4⟩ := g5
      obtain ⟨sm, k5⟩ := zero_write W g2 g3 g6.1 k3 k4
      rcases x with ⟨fp, op⟩
      simp only at k5; subst k5
      obtain ⟨c2, p2⟩ := write_ordinary g1
      exact (W.ha.not_cause_rf hrf (W.ha.base_cause (polls_over h1 g1 (.inl hpc) g6.2 c2) (proxy_own h1 (by simp)) p2)).elim
    · have hy := (by decide : ∀ x ∈ putL, x.2.2 ≤ 17152 ∨ 17280 ≤ x.2.1 ∨ x.1 = 304) y g6
      obtain ⟨g7', rfl⟩ := put304 W g1 g2 g3 g5 (by omega)
      have : l ∈ gl k (bufA k + 17152 + 8 * u.2.val) 8 := by simp only [Exec.In, Exec.fp, g1] at hl; exact hl
      obtain ⟨j3, k3, k4⟩ := mem_gl this
      have := KLaunch.allocLoc_inj k2 k4
      obtain he : u.2.val = e := by omega
      rw [he] at g1
      exact ⟨u, j, j', g1⟩
    · omega
  have big : ¬n % 2 ^ 64 < 4294967296 % 2 ^ 64 := fun h => by rw [op_lt, ite_eq_left h] at h2; cases h2
  have hN : rowsOf C (rows k) e ≤ 17280 := (told_lanes W).each _ (by omega)
  have hn : n = 4294967296 + rowsOf C (rows k) e := by
    rcases one_source W.ha f2 (fun {w l} hrf => (src hrf).imp_right fun ⟨u, j, j', g1⟩ => ⟨.inl (.of_acc h1 g1 (.inr ⟨by simp [ScopeIncludes, scope?, acc?, h1, Op.scope?, Op.mapR], by simp [ScopeIncludes, scope?, acc?, g1, Op.scope?, Op.mapR]⟩)), fun l' hl' => by simp only [Exec.In, Exec.fp, g1]; exact (hin l').1 hl'⟩) with h0 | ⟨w, hwi, hw⟩
    · exfalso
      refine big (lt_of_le_of_lt (byte_le (w := 8) (b := 0) (Nat.mod_lt _ (by decide)) fun i0 hi0 => .inl ?_) (by decide))
      obtain ⟨e0, l, hrf, hal, g1 | ⟨t', j2, j', x, rc, g1, -⟩⟩ := byte_from W f1 f2 f3 (by omega) (by omega) hi0
      · have hz := KLaunch.Holds.init W.set.admits (W.set.host.words.2 (17152 + 8 * e + i0) (by omega) (by omega)) (j := 0) (l := l) (by decide) (by
          rw [show inBuffer k (17152 + 8 * e + i0) + 0 = bufA k + 17152 + 8 * e + i0 by unfold inBuffer; change bufA k + _ + 0 = _; omega]; exact hal)
        have := g1.2 _ hz
        rw [show (2 : Nat) ^ 64 = 256 ^ 8 by norm_num]
        interval_cases i0 <;> omega
      · exact (not_init_own g1 (h0 _ _ hrf)).elim
    · obtain ⟨-, k2⟩ := gl_at W (v := bufA k + 17152 + 8 * e) (w := 8) (by omega) (by omega)
      obtain ⟨l0, k3, -⟩ := k2 0 (by decide)
      obtain ⟨u, j, j', g1⟩ := (src (hw l0 ((hin l0).2 (List.mem_of_getElem? k3)))).resolve_left hwi
      have hwv : W.H.wv w = .num (4294967296 + rowsOf C (rows k) e) := by simp [Exec.wv, g1, Exec.acc?, Op.mapR]
      have hrv : W.H.rv r = W.H.wv w := W.ha.rv_eq f2 hw (by rw [f1]; simp only [Exec.fp, g1, Ev.fp]) (.inr ⟨_, 8, hwv, fun l hl => ?_, ?_⟩)
      · rw [f3, hwv] at hrv; exact Val.num.inj hrv
      · rw [f1] at hl
        obtain ⟨j, -, h5⟩ := mem_gl hl
        obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
        obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h5
        rw [hsp]; rfl
      · rw [f1, (gl_at W (v := bufA k + 17152 + 8 * e) (w := 8) (by omega) (by omega)).1, show 2 ^ (8 * 8) = 2 ^ 64 by rfl]; omega
  rw [ans_is W hi (by decide) (by rw [hpc]; decide), hpc, line627]
  change ((W.st t (i + 1)).regs 465).getD 0 % 2 ^ 32 = _
  rw [h3, Option.getD_some, hn, show 8 * 8 = 64 by rfl]; omega
theorem told_all_right (W : World k d C) : Totals W (rowsOf C (rows k)) := ⟨told_lanes W, told_whole W⟩

end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.told_all_right
