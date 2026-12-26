import Kernels.MegaMoeEightGpus.Jobs6
import Kernels.MegaMoeEightGpus.EpiE
import Kernels.MegaMoeEightGpus.FarewellZero

/-!
# What a kernel that has ended leaves in the tickets' counters and the slices' counts

Block 0's warp 0 sets both to 0 behind the farewell (808 to 815, by one lane; 821), so after every draw and every add. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem walk_lines : (∀ p ∈ (List.range 30).map (791 + ·), p ∉ [793, 796, 799, 807] → Warp.succs p (line p).1 (line p).2 = [p + 1]) ∧ line 799 = (some (609, true), .bra 816) ∧ look (bankAt 799) 609 = some (.binary (.setp .ne 32 false) (.var 284) (.lit 0)) ∧
    line 807 = (some (615, true), .bra 816) ∧ look (bankAt 807) 615 = some (.binary (.setp .eq 32 false) (.var (ans 804 0)) (.lit 0)) ∧ soleOk 803 808 = true ∧ headOf 807 ≤ 803 := by decide +kernel
theorem exit_line : ((List.range len).all fun p => match (line p).2 with | .exit => Nat.beq p 6486 || Nat.beq p 6502 | _ => true) = true := by decide +kernel
theorem exit_role : roleAt 6502 = 0 ∧ Warp.succs 6486 (line 6486).1 (line 6486).2 = [] := by decide +kernel
theorem line821 : line 821 = (none, .st .weak (.sp .global) 4 (.disp 618 64 0) [.imm 0]) ∧ rd (bankAt 821) (.disp 618 64 0) = some (.disp (.var 109728) 64 0) ∧ ((109729, some (Term.unary .mov (.unary .mov (.var 1)))) ∈ edge 820 821) := ⟨by rfl, by decide +kernel, by decide +kernel⟩
theorem line5176_ : line 5176 = (none, .red (.strong (.relaxed, .release) .gpu) (.sp .global) 4 1 (.alu (.add 32)) (.disp 4599 64 0) [.reg 4600]) ∧ rd (bankAt 5176) (.reg 4600) = some (.lit 1) := ⟨by rfl, by decide +kernel⟩
theorem site_slices : (∀ x ∈ siteL, x.2.2.1 < 21013472 → 21009152 < x.2.2.2 → x.1 = 5176 ∨ x.1 = 821) ∧ ∀ o < 60, 28 ≤ o → ∃ d ∈ pulls, ∃ q < 2, ctrOf d.m d.two q = o - o % 4 := by decide +kernel

namespace World
theorem late_tab : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 5767, 0), (6492, 6502, 0)]) [(5777, 1)] q = true := tab_ok (by decide +kernel)
theorem late_role : ∀ w < 8, ∀ r < 2, (roleAt 5176).testBit (2 * w + r) = false := by decide +kernel
theorem late_fore {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = 5176) : Fore W t i := by
  have hw : 8 ≤ wp t := by
    by_contra hw
    have := role hi hp (by omega)
    rw [h, late_role _ (by omega) _ (rk_lt t)] at this; cases this
  have h1 := (W.way t).pot late_tab hi.le (a := 0) (by change W.pc t i < _; rw [h]; decide) (by change tab _ (W.pc t i) = _; rw [h]; decide)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1
  unfold Fore
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact ⟨by omega, by omega⟩
/-- A clearing of a word, behind the farewell. -/
def Wipes (W : World k C) (w0 : Nat) (e : W.E) : Prop := ∃ (t : Thread k) (i : Nat), W.H.ev e = .own t (t, i) 0 (.acc ⟨bytesOf k k.r w0 4, .write .weak 0⟩) ∧ Aft W t i
/-- An update of a word, before the farewell. -/
def Bumps (W : World k C) (w0 : Nat) (e : W.E) : Prop := ∃ (t : Thread k) (i : Nat) (s : Strength (Rd × Wr)) (u : Upd) (m : _) (v : Val), W.H.ev e = .own t (t, i) 0 (.acc ⟨bytesOf k k.r w0 4, .rmw s u m v⟩) ∧ Fore W t i ∧ W.H.tcgen05 e = false ∧ W.H.proxy e = .generic

/-- **A word that all update before the farewell and that is cleared behind it is left at 0.** -/
theorem zeroed_of (U : W.X.Each Uses) (O : Opened W) {w0 b : Nat} (hb : b < 4) (hz : ∃ z, Wipes W w0 z) (h : ∀ w, W.Mine w → W.H.Writes w → W.H.In w (buf k (w0 + b)) → Wipes W w0 w ∨ Bumps W w0 w) : Zeroed W (w0 + b) := by
  classical
  let A := W.X.fin.toFinset.filter fun w => W.Mine w ∧ W.H.Writes w ∧ W.H.In w (buf k (w0 + b))
  have mem : ∀ {w}, w ∈ A ↔ W.Mine w ∧ W.H.Writes w ∧ W.H.In w (buf k (w0 + b)) := fun {w} => by
    simp only [A, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨(mine_iff.1 h.1).not_init, h⟩⟩
  have facts : ∀ {e}, Wipes W w0 e → W.Mine e ∧ W.H.Writes e ∧ W.H.In e (buf k (w0 + b)) := fun {e} ⟨t, i, h, _⟩ =>
    ⟨⟨t, by simp [Exec.thOf, h]⟩, by simp [Exec.Writes, Exec.acc?, h, Op.writes], by rw [Exec.In, fp_word W.set.gpu h]; exact mem_word.2 ⟨b, hb, rfl⟩⟩
  obtain ⟨c, hc⟩ := hz
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image A (fun c => (A.filter (W.H.co · c)).card) ⟨c, mem.2 (facts hc)⟩
  have last : ∀ w ∈ A, w = z ∨ W.H.co w z := fun w hw => or_iff_not_imp_left.2 fun hwz => by
    obtain ⟨z1, z2, z3⟩ := mem.1 hz
    obtain ⟨h1, h2, h3⟩ := mem.1 hw
    refine (W.ha.wf.co_total w z h2 z2 ⟨_, h3, z3⟩ hwz).resolve_right fun q => ?_
    refine absurd (hmax w hw) (Nat.not_le.2 (Finset.card_lt_card ⟨fun a ha => ?_, fun sub => ?_⟩))
    · obtain ⟨haA, hac⟩ := Finset.mem_filter.1 ha
      exact Finset.mem_filter.2 ⟨haA, W.ha.wf.co_trans _ _ _ hac q ⟨_, (mem.1 haA).2.2, h3⟩⟩
    · exact W.ha.wf.co_irrefl z (Finset.mem_filter.1 (sub (Finset.mem_filter.2 ⟨hz, q⟩))).2
  obtain ⟨z1, z2, z3⟩ := mem.1 hz
  have hW : Wipes W w0 z := by
    refine (h z z1 z2 z3).resolve_right fun ⟨t, i, s, u, m, v, k1, k2, k3, k4⟩ => ?_
    obtain ⟨t', i', g1, g2⟩ := id hc
    obtain ⟨c1, c2, c3⟩ := facts hc
    have hne : z ≠ c := by
      rintro rfl
      have h1 : W.H.Reads z := by simp [Exec.Reads, Exec.acc?, k1, Op.reads]
      simp [Exec.Reads, Exec.acc?, g1, Op.reads] at h1
    have hco := W.ha.co_of_cause z2 c2 ⟨_, z3, c3⟩ hne (W.ha.base_cause (grid_cross U O.begins k1 g1 k2 g2 k3 (by simp [Exec.tcgen05, g1])) k4 (proxy_own g1 (by simp)) (by simp [Exec.address, k1, g1, Ev.fp]))
    rcases last c (mem.2 (facts hc)) with h | h
    · exact hne h.symm
    · exact W.ha.wf.co_irrefl _ (W.ha.wf.co_trans _ _ _ hco h ⟨_, z3, z3⟩)
  obtain ⟨t, i, g1, -⟩ := hW
  right
  intro b' hb'
  obtain rfl : b' = 0 := by omega
  refine ⟨z, z1, ⟨z2, z3, fun j _ => ?_⟩, fun w h1 h2 h3 => last w (mem.2 ⟨h1, h2, h3⟩)⟩
  rw [show W.X.H.wv z = .num 0 by simp [Exec.wv, Exec.acc?, g1]]; exact (part_eight _ _).trans (by simp)

/-- **When the launch has ended, warp 0 of block 0 has come by its clearings**: all lanes by 820, the elected one by 808 to 815. -/
theorem walked (U : W.X.Each Uses) (B : Begins W) (ov : Over W) {u : Thread k} (h0 : u.1.val = 0) (hw : wp u = 0) {K : Nat} (hK : 808 ≤ K ∧ K ≤ 820) (hel : K < 816 → Epi.chosen u = ln u) : ∃ n, n + 1 < (W.runs u).length ∧ W.Past u (n + 1 + 1) ∧ W.pc u n = K ∧ W.pc u (n + 1) = K + 1 := by
  obtain ⟨w1, l1, l2, l3, l4, l5, l6⟩ := walk_lines
  obtain ⟨-, -, -, zl, -⟩ := zero_way
  obtain ⟨n0, a1, a2, a3⟩ := zeros_there U B ov h0 (by unfold wp at hw; omega) (K := 0) (by decide)
  obtain ⟨ex, nE, q, hex⟩ := ov u
  have hex : W.H.ev ex = .own u (u, nE) q .exit := hex
  have hE := ev_len hex
  have pE := past_of hex
  have cE : W.pc u nE = 6486 := by
    obtain ⟨n', m, rc, h1, h2, h3⟩ := own_pos hex
    cases h1
    have hv := valid_of_ev hex (by simp) h2
    obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
    have hc := (W.nx h2).fetch
    have h6 : (line (W.pc u nE)).2 = .exit := by
      unfold Valid at hv
      rw [hc] at hv
      obtain ⟨_, _, v⟩ := hv
      by_contra he
      have := step_common (fun a mb cm e => W.X.no_cancel u (line (W.pc u nE)).1 a mb cm (e ▸ List.mem_of_getElem? hc)) he v st (List.mem_of_getElem? h4) _ (List.mem_of_getElem? h5)
      simp at this
    have h7 := List.all_eq_true.1 exit_line (W.pc u nE) (List.mem_range.2 ((W.way u).pc_lt hE))
    rw [h6] at h7
    simp only [Bool.or_eq_true, Nat.beq_eq] at h7
    refine h7.resolve_right fun h8 => ?_
    have := (fit hE.le pE (by omega)).2
    rw [h8, exit_role.1, Nat.zero_testBit] at this; cases this
  have step : ∀ {m : Nat}, m < nE → W.pc u (m + 1) ∈ Warp.succs (W.pc u m) (line (W.pc u m)).1 (line (W.pc u m)).2 := fun {m} hm => by
    rcases (W.way u).goes (i := m) (by omega) with h | ⟨h, -⟩
    · exact ((W.way u).goes_len (i := m + 1) (by omega) h).elim
    · exact h
  have plain : ∀ {m : Nat}, m < nE → 791 ≤ W.pc u m → W.pc u m ≤ 820 → W.pc u m ∉ [793, 796, 799, 807] → W.pc u (m + 1) = W.pc u m + 1 := fun {m} hm h1 h2 h3 => by
    have h4 := step hm
    rw [w1 _ (List.mem_map.2 ⟨W.pc u m - 791, List.mem_range.2 (by omega), by omega⟩) h3] at h4
    exact List.mem_singleton.1 h4
  have hin : ∀ {q}, within [(791, K + 1)] q = true ↔ 791 ≤ q ∧ q < K + 1 := inn
  have ht : u.2.val < 32 := by unfold wp at hw; omega
  have hlt : n0 ≤ nE := by
    by_contra h
    rcases (W.way u).goes (i := nE) hE with h1 | ⟨h1, -⟩
    · exact (W.way u).goes_len (i := nE + 1) (by omega) h1
    · rw [show (W.st u nE).pc = 6486 from cE, exit_role.2] at h1; cases h1
  obtain ⟨n, c1, c2, c3⟩ := (W.way u).must_pass (S := [(791, K + 1)]) (K := K) (a := n0) (i := nE) hlt (hin.2 (by change 791 ≤ W.pc u n0 ∧ W.pc u n0 < _; omega)) (fun m m1 m2 m3 m4 => by
    have m3 : 791 ≤ W.pc u m ∧ W.pc u m < K + 1 := hin.1 m3
    have m4 : W.pc u m ≠ K := m4
    refine hin.2 ?_
    change 791 ≤ W.pc u (m + 1) ∧ W.pc u (m + 1) < _
    have hm : m < (W.runs u).length := by omega
    by_cases h3 : W.pc u m ∈ [793, 796, 799, 807]
    swap
    · have := plain m2 m3.1 (by omega) h3; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
    have pass : ∀ {q r n : Nat}, (q, r, n) ∈ [(788, 604, 383), (793, 607, 255), (796, 608, 127)] → 127 ≤ n ∧ n < 2 ^ 32 → W.pc u m = q → W.pc u (m + 1) = q + 1 := fun {q r n} hx hn hq => by
      obtain ⟨k1, k2⟩ := zl _ hx
      by_contra h
      have := (took_br hm hq k1 k2).1 h
      simp only [Term.eval, op_gt, op_mov, (tid_num hm.le).1] at this
      rw [ite_eq_right (by omega)] at this; exact this rfl
    have hpm := pE.mono m2.le
    rcases h3 with h | h | h | h
    · have := pass (.tail _ (.head _)) (by decide) h; omega
    · have := pass (.tail _ (.tail _ (.head _))) (by decide) h; omega
    · have h5 : W.pc u (m + 1) = 799 + 1 := by
        by_contra h5
        have := (took_br hm h l1 l2).1 h5
        simp only [Term.eval, op_ne, (wp_num hm.le hpm (by omega)).1, hw] at this
        exact this rfl
      omega
    · by_cases h5 : W.pc u (m + 1) = 807 + 1
      · omega
      have h6 : W.pc u (m + 1) = 816 := by
        have h7 := step m2
        rw [h, show Warp.succs 807 (line 807).1 (line 807).2 = [816, 808] by decide +kernel] at h7
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h7; omega
      by_cases h7 : 816 ≤ K
      · omega
      exfalso
      have h1 := (took_br hm h l3 l4).1 h5
      simp only [Term.eval, op_eq] at h1
      have h1 := ite10 h1
      obtain ⟨x', c, a', m', t0, k1, k2, k3, k4, k5⟩ := sole_lines l5
      obtain ⟨f1, f2, f3, f4⟩ := (W.way u).at_ (q := 803) hm.le h (by decide) l6 (by decide)
      obtain ⟨l, -, ⟨q, q1, q2⟩, -, f6⟩ := mark (j := m - (807 - 803)) (by omega) f2 f4 (W.clean (hpm.mono (by omega))) k1 k2 k3 k4 k5
      obtain ⟨-, -, b3⟩ := ans_back W hm.le h (by decide) (s := 803 + 1) (by exact l6.trans (by decide)) (by decide)
      rw [show m - (807 - (803 + 1)) + 1 = m - (807 - 803) + 1 + 1 by omega, f6] at b3
      have : l = ln u := by rw [← q2, ← hel (by omega)]; unfold Epi.chosen; rw [q1]; rfl
      rw [b3, ite_eq_left this] at h1; cases h1) (by
    rw [Bool.eq_false_iff]; intro h; have h : 791 ≤ W.pc u nE ∧ W.pc u nE < K + 1 := hin.1 h; omega)
  have c3 : W.pc u n = K := c3
  have h4 := plain c2 (by omega) (by omega) (by rw [c3]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rw [c3] at h4
  have h5 : n + 1 < nE := by rcases Nat.lt_or_eq_of_le (show n + 1 ≤ nE from c2) with h | h; exacts [h, by rw [h, cE] at h4; omega]
  exact ⟨n, by omega, pE.mono h5, c3, h4⟩

/-- The lane of block 0's warp 0 with a number. -/
theorem lane_zero (W : World k C) {l : Nat} (h : l < 32) : ∃ u : Thread k, u.1.val = 0 ∧ wp u = 0 ∧ ln u = l := W.thread 0 0 l (by decide) (by decide) h

/-- **The tickets' counters are left at 0.** -/
theorem counters_zeroed (U : W.X.Each Uses) (O : Opened W) (ov : Over W) {o : Nat} (h1 : 28 ≤ o) (h2 : o < 60) : Zeroed W o := by
  obtain ⟨d, hd, q, hq, hc⟩ := site_slices.2 o h2 h1
  have hm := (pulls_low d hd).1
  have hx : ∃ d' ∈ pulls, d'.m = d.m ∧ d'.two = d.two := ⟨d, hd, rfl, rfl⟩
  have ho : o = ctrOf d.m d.two q + o % 4 := by omega
  rw [ho]
  refine zeroed_of U O (Nat.mod_lt _ (by decide)) ?_ fun w mw hw hin => ?_
  · -- the elected lane's
    obtain ⟨u0, a1, a2, a3⟩ := lane_zero W (l := 0) (by decide)
    obtain ⟨u, b1, b2, b3⟩ := lane_zero W (Epi.chosen_lt W.set u0)
    have hch : Epi.chosen u = ln u := by rw [b3]; exact Epi.chosen_same W ⟨by rw [Fin.ext_iff, b1, a1], by rw [b2, a2]⟩
    obtain ⟨x, hx', hxo⟩ : ∃ x ∈ wipes, x.2 = ctrOf d.m d.two q := (by decide : ∀ d ∈ pulls, ∀ q < 2, ∃ x ∈ wipes, x.2 = ctrOf d.m d.two q) d hd q hq
    have hb := (by decide : ∀ x ∈ wipes, 808 ≤ x.1 ∧ x.1 ≤ 815) x hx'
    obtain ⟨n, c1, c2, c3, -⟩ := walked U O.begins ov b1 b2 (K := x.1) (by omega) fun _ => hch
    have hn : n < (W.runs u).length := by omega
    obtain ⟨r1, r2⟩ := wipe_rec hn (c2.mono (by omega)) hx' c3
    obtain ⟨z, hz⟩ := there1 hn (c2.mono (Nat.le_succ _)) r1
    exact ⟨z, u, n, hxo ▸ hz, r2⟩
  · rcases ctr_writer hm hq hx mw hw (Nat.mod_lt o (by decide)) hin with h | ⟨t, i, x, hx', k1, k2⟩
    · obtain ⟨d', hd', t, i, v, k1, -, -, -, k2, k3, k4⟩ := mem_draws.1 h
      exact .inr ⟨t, i, _, _, _, _, k1, draw_early k3 k4 (by have := (pulls_low d' hd').2; omega), by simp [Exec.tcgen05, k1], proxy_own k1 (by simp)⟩
    · have k3 := wipe_word hm hq hx' k1 (Nat.mod_lt o (by decide)) hin
      exact .inl ⟨t, i, k3 ▸ k1, (wipe_ev k1 hx' k2).2.2.2.2⟩

/-- What 821 stores. -/
theorem slice_wipe {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 821) : (W.runs t)[i] = ⟨[[.acc ⟨bytesOf k k.r (21009152 + 4 * W.ρ t i 109729) 4, .write .weak 0⟩]], []⟩ ∧ W.ρ t i 109729 < 1080 := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨h1, h2⟩ := loop821 hi.le hp hpc
  have h64 := (W.set.buf_low W.set.gpu).1
  unfold At.size at h64
  refine ⟨N.rec_st1 (y := 0) ((congrArg line hpc).trans line821.1) (v := C.buffer k.r k.r + (21009152 + 4 * W.ρ t i 109729)) ?_ (W.set.bytes_buf t W.set.gpu (by unfold At.size; omega) (by decide) (by decide) (by omega)) rfl, h1⟩
  rw [rd_ok N.win N.lt32 N.on.2 (t := .disp (.var 109728) 64 0) (by rw [show (W.st t i).pc = 821 from hpc]; exact line821.2.1), show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval]
  rw [h2]; congr 1; omega
/-- What 5176 adds. -/
theorem slice_bump {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5176) : ∃ x < 11, ∃ v, (W.runs t)[i] = ⟨[[.acc ⟨bytesOf k k.r (21009152 + 4 * x) 4, .rmw (.strong (.relaxed, .release) .gpu) (.atom (.alu (.add 32)) [1] 4) none v⟩]], []⟩ := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := line5171
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hv' := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 5176 from hpc]; exact a5)
  have hc := (W.way t).passed1 (i := i) (p := 5176) (q := 5171) (r := 4596) (u := 5178) hi.le hpc (by decide) a3 (by decide) a1 a2 (by decide +kernel)
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval] at hv'
  have hb : (W.ρ t i 1036) = C.buffer k.r k.r := buf_at hi.le hp (by omega) (by change W.pc t i < 6503; omega)
  have h64 := (W.set.buf_low W.set.gpu).1
  unfold At.size at h64
  simp only [Term.eval, op_add, op_wide32, hb] at hv'
  simp only [Term.eval, op_lt] at hc
  have h3 : 3 ≤ W.ρ t i 27604 := by
    by_contra h3; rw [ite_eq_left (by omega)] at hc; cases hc
  have h10 := (last_unit i hi.le hp).2 (by omega) h3
  generalize W.ρ t i 27612 = x at *
  have h11 : x < 11 := by omega
  have hv : (W.st t i).val (env k t) (.disp 4599 64 0) = some (C.buffer k.r k.r + (21009152 + 4 * x)) := hv'.trans (congrArg some (by omega))
  obtain ⟨u, h⟩ := N.rec_red1 ((congrArg line hpc).trans line5176_.1) rfl hv (W.set.bytes_buf t W.set.gpu (by unfold At.size; omega) (by decide) (by decide) (by omega)) (rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 5176 from hpc]; exact line5176_.2))
  exact ⟨x, h11, _, h⟩

/-- **The counts of the shared expert's slices are left at 0.** -/
theorem slices_zeroed (U : W.X.Each Uses) (O : Opened W) (ov : Over W) {o : Nat} (h1 : 21009152 ≤ o) (h2 : o < 21013472) : Zeroed W o := by
  have who : ∀ w, W.Mine w → W.H.Writes w → W.H.In w (buf k o) → ∃ (t : Thread k) (i x : Nat), i < (W.runs t).length ∧ W.Past t i ∧ 21009152 + 4 * x ≤ o ∧ o < 21009152 + 4 * x + 4 ∧
      ((∃ v, W.H.ev w = .own t (t, i) 0 (.acc ⟨bytesOf k k.r (21009152 + 4 * x) 4, .rmw (.strong (.relaxed, .release) .gpu) (.atom (.alu (.add 32)) [1] 4) none v⟩) ∧ x < 11 ∧ W.pc t i = 5176) ∨ W.H.ev w = .own t (t, i) 0 (.acc ⟨bytesOf k k.r (21009152 + 4 * x) 4, .write .weak 0⟩) ∧ W.pc t i = 821) := fun w mw hw hin => by
    have inn' : ∀ {t : Thread k} {i j x : Nat} {op}, W.H.ev w = .own t (t, i) j (.acc ⟨bytesOf k k.r (21009152 + 4 * x) 4, op⟩) → 21009152 + 4 * x ≤ o ∧ o < 21009152 + 4 * x + 4 := fun {t i j x op} h => by
      rw [Exec.In, fp_word W.set.gpu h] at hin
      obtain ⟨b, hb, e⟩ := mem_word.1 hin
      have e : o = 21009152 + 4 * x + b := (Front.Loc.heap.inj (Prod.mk.inj e).2).2
      omega
    rcases put_site mw hw W.set.gpu hin with ⟨t, i, j, a, L, x, x1, x2, -, x3, x4⟩ | ⟨-, -, h⟩
    · have hev := L.ev
      rcases site_slices.1 x x1 (by omega) (by omega) with h | h
      · have hpc : W.pc t i = 5176 := x2.symm.trans h
        obtain ⟨y, hy, v, hr⟩ := slice_bump L.lt L.past hpc
        obtain ⟨rfl, e⟩ := rec_one hev (List.getElem?_eq_getElem L.lt) (by rw [hr])
        rw [e] at hev
        exact ⟨t, i, y, L.lt, L.past, (inn' hev).1, (inn' hev).2, .inl ⟨v, hev, hy, hpc⟩⟩
      · have hpc : W.pc t i = 821 := x2.symm.trans h
        obtain ⟨hr, -⟩ := slice_wipe L.lt L.past hpc
        obtain ⟨rfl, e⟩ := rec_one hev (List.getElem?_eq_getElem L.lt) (by rw [hr])
        rw [e] at hev
        exact ⟨t, i, _, L.lt, L.past, (inn' hev).1, (inn' hev).2, .inr ⟨hev, hpc⟩⟩
    · omega
  have at_821 : ∀ {t : Thread k} {i : Nat}, i < (W.runs t).length → W.Past t i → W.pc t i = 821 → Aft W t i := fun hi hp h => aft_wipe hi hp (by omega)
  -- the word of the byte
  obtain ⟨x, b, hb, rfl⟩ : ∃ x b, b < 4 ∧ o = 21009152 + 4 * x + b := ⟨(o - 21009152) / 4, (o - 21009152) % 4, Nat.mod_lt _ (by decide), by omega⟩
  by_cases hw : ∃ w, W.Mine w ∧ W.H.Writes w ∧ W.H.In w (buf k (21009152 + 4 * x + b))
  swap
  · exact .inl fun w h1 h2 h3 => hw ⟨w, h1, h2, h3⟩
  refine zeroed_of U O hb ?_ fun w mw hw hin => ?_
  · obtain ⟨w, w1, w2, w3⟩ := hw
    obtain ⟨t, i, y, hi, hp, y1, y2, ⟨v, -, hy, -⟩ | ⟨g, hpc⟩⟩ := who w w1 w2 w3
    · obtain rfl : y = x := by omega
      obtain ⟨u, b1, b2, b3⟩ := lane_zero W (show y < 32 by omega)
      obtain ⟨n, c1, c2, c3, c4⟩ := walked U O.begins ov b1 b2 (K := 820) (by omega) fun h => by omega
      have hy' : W.ρ u (n + 1) 109729 = y := by
        rw [edge_far W (show n < (W.runs u).length by omega) c3 c4 rfl line821.2.2 rfl]
        simp only [Term.eval, op_mov, (tid_num (show n ≤ (W.runs u).length by omega)).1]
        unfold wp at b2; unfold ln at b3; omega
      obtain ⟨m, hm⟩ : ∃ m, m = n + 1 := ⟨_, rfl⟩
      rw [← hm] at c1 c2 c4 hy'
      have hr := (slice_wipe c1 (c2.mono (Nat.le_succ m)) c4).1
      rw [hy'] at hr
      obtain ⟨z, hz⟩ : ∃ z, W.H.ev z = .own u (u, m) 0 (.acc ⟨bytesOf k k.r (21009152 + 4 * y) 4, .write .weak 0⟩) := by
        exact there1 c1 c2 hr
      exact ⟨z, u, m, hz, at_821 c1 (c2.mono (Nat.le_succ m)) c4⟩
    · obtain rfl : y = x := by omega
      exact ⟨w, t, i, g, at_821 hi hp hpc⟩
  · obtain ⟨t, i, y, hi, hp, y1, y2, ⟨v, g, hy, hpc⟩ | ⟨g, hpc⟩⟩ := who w mw hw hin
    · obtain rfl : y = x := by omega
      exact .inr ⟨t, i, _, _, _, v, g, late_fore hi hp hpc, by simp [Exec.tcgen05, g], proxy_own g (by simp)⟩
    · obtain rfl : y = x := by omega
      exact .inl ⟨t, i, g, at_821 hi hp hpc⟩
end World
end Lachesis.MegaMoeEightGpus
