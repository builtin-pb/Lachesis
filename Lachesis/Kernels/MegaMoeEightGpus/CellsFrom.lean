import Kernels.MegaMoeEightGpus.CellsSafe

/-! # Which write each read of a cell takes -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i i' j n c x y r : Nat} {a e i0 w : W.E}

namespace World
/-- A tile has at most 192 rows. -/
theorem CWork.rows (TN : Sums W) {o : AsyncOp} {c' : Nat} (w : CWork W c x y e i0 t i n o) (hP : W.Posted c' n 5 r) (hc : ld t.1 = ld c') : r16 r ≤ 192 := by
  obtain ⟨w6, r0⟩ := solo_role (in_runs w.issue) (past_of w.issue) (List.mem_append_left _ w.pc)
  obtain ⟨n2, k1, k2, k3, k4, -⟩ := mat_rows TN w6 r0 (in_runs w.issue).le (past_of w.issue) ((by decide : ∀ p ∈ matLs, 2110 ≤ p ∧ p < 2377) _ w.pc)
  have := w.rnd
  obtain rfl : n2 = n := by omega
  rw [post_pair TN k2 hP hc] at k4
  unfold r16; omega
theorem acc_col (hy : AccOf k c n (r16 r) (k.own (.cell c x y))) (hr : r16 r ≤ 192) : x < 128 ∧ n % 2 = y / 192 ∧ y < 384 := by
  obtain ⟨_, hx, y', g1, g2⟩ := hy
  have g2 := (Prod.mk.inj g2).2
  injection g2 with _ h1 h2
  have := Nat.mod_lt n (show 0 < 2 by decide)
  omega

/-- What a unit writes to a cell is a product's or a copy's. -/
theorem put_of (h : CU W c x y w) (hl : W.H.In w (k.own (.cell c x y))) (hw : W.H.Writes w) (hu : ∃ i0 b, W.H.ev w = .unit i0 b) :
    (∃ (t : Thread k) (i n r : Nat) (i0 : W.E) (b : Access Loc W.E .unit) (m : Nat), CWork W c x y w i0 t i n (.mma (192 * (n % 2)) (256, r16 r)) ∧ W.H.ev w = .unit i0 b ∧ b.op = .write .weak m ∧ W.Posted t.1 n 5 r ∧ W.pc t i ∈ mmaLs ∧ (∀ l, l ∈ b.fp ↔ AccOf k c n (r16 r) l) ∧ n % 2 = y / 192 ∧ y < 384) ∨
    ∃ (t : Thread k) (i n r : Nat) (i0 q0 : W.E), CWork W c x y w i0 t i n (.tcCp true) ∧ W.H.ev w = .unit i0 ⟨cpCells k c (x / 32) (cpCol (W.pc t i) r), .copy q0⟩ ∧ W.Posted t.1 n 5 r ∧ W.pc t i ∈ cpLs ∧ cpCol (W.pc t i) r ≤ y ∧ y < cpCol (W.pc t i) r + 4 := by
  cases h with
  | grant h => obtain ⟨_, _, h'⟩ := hu; rw [h] at h'; cases h'
  | free h => obtain ⟨_, _, h'⟩ := hu; rw [h] at h'; cases h'
  | load h => simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw
  | scal h _ _ _ _ _ _ _ _ _ _ hop => obtain ⟨v, h1⟩ := hop; simp [Exec.Writes, Exec.acc?, h, h1, Op.writes] at hw
  | @prod t i n r i0 b h h0 hw6 hrk hc hpc hn hP hr hfp hy hop =>
    obtain ⟨m, h1⟩ := hop.resolve_right fun ⟨_, v, h1⟩ => by simp [Exec.Writes, Exec.acc?, h, h1, Op.writes] at hw
    refine .inl ⟨t, i, n, r, i0, b, m, ⟨⟨b, h, (hfp _).2 hy, by rw [h1]; rfl⟩, h0, rfl, List.mem_append_left _ hpc, hn, hc⟩, h, h1, hP, hpc, hfp, ?_⟩
    obtain ⟨_, _, y', h1, h2⟩ := hy
    have h2 := (Prod.mk.inj h2).2
    injection h2 with _ _ h2
    have := Nat.mod_lt n (show 0 < 2 by decide)
    have : r16 r ≤ 192 := by unfold r16; omega
    omega
  | @copy t i n r i0 q0 h h0 hw6 hrk hc hpc hn hP hr hy =>
    exact .inr ⟨t, i, n, r, i0, q0, ⟨⟨_, h, (unit_cell h).1 hl, rfl⟩, h0, rfl, List.mem_append_right _ hpc, hn, hc⟩, h, hP, hpc, hy⟩

/-- **A read takes no value from before a write that comes before it, nor from after itself**: what it takes, a unit wrote. -/
theorem from_src (hX : k.prog.Executes W.X.all W.H) (TN : Sums W) (NC : Counted W.X) (L : Lent W) (hx : x < 128) (hy : y < 512) (hle : W.H.In e (k.own (.cell c x y))) (hue : ∃ i0 b, W.H.ev e = .unit i0 b) (hla : W.H.In a (k.own (.cell c x y))) (hua : ∃ i0 b, W.H.ev a = .unit i0 b) (hwa : W.H.Writes a) (h : W.H.BaseCause a e) (hne : a ≠ e) (hrf : W.H.rf w (k.own (.cell c x y)) e) (hwne : w ≠ a) :
    CU W c x y w ∧ W.H.In w (k.own (.cell c x y)) ∧ W.H.Writes w ∧ (∃ i0 b, W.H.ev w = .unit i0 b) ∧ ¬W.H.BaseCause e w ∧ ¬W.H.BaseCause w a := by
  have new : ∀ {z : W.E}, (∃ i0 b, W.H.ev z = .unit i0 b) → ¬W.H.IsInit z := fun ⟨_, _, h1⟩ ⟨_, _, h2⟩ => by rw [h1] at h2; cases h2
  obtain ⟨hw, -, hlw, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  have use : ∀ {z : W.E}, ¬W.H.IsInit z → W.H.In z (k.own (.cell c x y)) → CU W c x y z := fun h1 h2 => cell_use TN h2 h1 hx hy
  have cau : ∀ {z z' : W.E}, ¬W.H.IsInit z → ¬W.H.IsInit z' → W.H.In z (k.own (.cell c x y)) → W.H.In z' (k.own (.cell c x y)) → W.H.BaseCause z z' → z ≠ z' → W.H.Cause z z' := fun h1 h2 h3 h4 h5 h6 => h5.cause h6 (cell_proxy (use h1 h3) h3) (cell_proxy (use h2 h4) h4) ((cell_addr (use h1 h3) h3).trans (cell_addr (use h2 h4) h4).symm)
  have hce := cau (new hua) (new hue) hla hle h hne
  have hwi : ¬W.H.IsInit w := fun hi => W.ha.no_read_init hrf hi hwa hla (new hua) hne hce
  have hU := use hwi hlw
  have n1 : ¬W.H.BaseCause e w := fun h1 => by
    by_cases h2 : e = w
    · subst h2; exact W.ha.rf_self hrf hwi
    · exact W.ha.not_cause_rf hrf (cau (new hue) hwi hle hlw h1 h2)
  have n2 : ¬W.H.BaseCause w a := fun h1 => W.ha.no_read_overwritten hrf hwa hla hwne.symm hne hce (W.ha.co_of_cause hw hwa ⟨_, hlw, hla⟩ hwne (cau hwi (new hua) hlw hla h1 hwne))
  refine ⟨hU, hlw, hw, ?_, n1, n2⟩
  rcases unit_or hU with h1 | ⟨u, j, v', cs', g1, g2, -, -, g5, -⟩ | ⟨u, j, v', cs', g1, g2, -, g4, -⟩
  · exact h1
  · exact (n2 (grant_first TN NC g1 g2 g5 (use (new hua) hla) hla hua)).elim
  · exact (n1 (free_last TN NC L g1 g2 (free_alloc g1) g4 (use (new hue) hle) hle hue)).elim

/-- **A load takes the round's last product.** -/
theorem load_from (hX : k.prog.Executes W.X.all W.H) (TN : Sums W) (NC : Counted W.X) (L : Lent W) {v : Val} (h : W.H.ev e = .unit i0 ⟨[k.own (.cell c x y)], .read .weak (.feed .tmem) v⟩) (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue .tcLd)) (hc : t.1.val = c) (hw : 8 ≤ wp t) (hpc : W.pc t i ∈ tcL) (hn : W.rnd t i = n + 1) (hP : W.Posted c n 5 r) (hy : AccOf k c n (r16 r) (k.own (.cell c x y))) (hrf : W.H.rf w (k.own (.cell c x y)) e) :
    ∃ (u : Thread k) (i' : Nat) (i1 : W.E) (b : Access Loc W.E .unit) (m : Nat), ld u.1 = ld c ∧ i' < (W.runs u).length ∧ W.pc u i' = 2339 ∧ stp W u i' = begins W u.1 (n + 1) ∧ W.rnd u i' = n + 1 ∧ W.H.ev i1 = .own u (u, i') 0 (.issue (.mma (192 * (n % 2)) (256, r16 r))) ∧ W.H.ev w = .unit i1 b ∧ b.op = .write .weak m ∧ ∀ l, l ∈ b.fp ↔ AccOf k c n (r16 r) l := by
  obtain ⟨u, i', a, i1, b, m, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := load_src hX TN NC h h0 hc hw hpc hn hP hy
  by_cases hwa : w = a
  · subst hwa; exact ⟨u, i', i1, b, m, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have wa : CWork W c x y a i1 u i' n (.mma (192 * (n % 2)) (256, r16 r)) := ⟨⟨b, h7, (h9 _).2 hy, by rw [h8]; rfl⟩, h6, rfl, by rw [h3]; decide, h5, h1⟩
  obtain ⟨hx, col⟩ := acc_col hy (wa.rows TN hP h1)
  have ha1 : W.H.Writes a := by simp [Exec.Writes, Exec.acc?, h7, h8, Op.writes]
  have oa : W.H.operand? a = none := by simp [Exec.operand?, Exec.acc?, h7, h8, Op.operand?]
  obtain ⟨hU, hl, hW, hu, n1, n2⟩ := from_src hX TN NC L hx (by omega) ((unit_cell h).2 (.head _)) ⟨_, _, h⟩ wa.of.2.2.1 ⟨_, _, h7⟩ ha1 h10 (fun h' => by subst h'; simp [Exec.Writes, Exec.acc?, h, Op.writes] at ha1) hrf hwa
  rcases put_of hU hl hW hu with ⟨u', j, n', r', i2, b2, m2, ww, g1, g2, g3, g4, g5, g6, -⟩ | ⟨u', j, n', r', i2, q0, ww, -, -, -, g5, -⟩
  · obtain rfl := wa.lane ww
    have ow : W.H.operand? w = none := by simp [Exec.operand?, Exec.acc?, g1, g2, Op.operand?]
    have hs := load_work TN NC h h0 hc hw hpc hn ww (col.1.trans g6.symm)
    rcases Nat.lt_trichotomy n' n with hlt | rfl | hlt
    · exact (n2 (ww.later TN NC wa hlt (g6.trans col.1.symm))).elim
    · obtain rfl : r' = r := post_pair TN g3 hP h1
      rcases Nat.lt_trichotomy j i' with hj | rfl | hj
      · exact (n2 (ww.piped wa hj (by rw [oa, ow]; simp [pipes]) nofun).reach).elim
      · exact ⟨u, j, i2, b2, m2, h1, h2, h3, h4, h5, ww.issue, g1, g2, g5⟩
      · -- the last product is the last
        exfalso
        obtain ⟨m, x0, q, b2, b3, b4, -, -, -, bq, b5, b6, b7, b8, b9⟩ := mat_step (in_runs ww.issue) (past_of ww.issue) ww.pc
        have := ww.rnd
        obtain rfl : m = n' := by omega
        have k1 : begins W u.1 (m + 1) = begins W u.1 m + lenAt W u.1 m := rfl
        have hd : x0 + (if W.pc u j < 2281 then 1 else 2) ≤ lenAt W u.1 m := by split <;> omega
        have hc1 : j - (W.pc u j - q) ≤ i' := by
          by_contra hc
          have : stp W u i' ≤ stp W u (j - (W.pc u j - q)) := cntL_mono (by omega)
          omega
        have c2 := b9 i' hc1 hj.le
        have c3 := b9 j (by omega) le_rfl
        have := (by decide : ∀ p ∈ mmaLs, p ≤ 2339) _ g4
        omega
    · rw [ite_eq_right (by omega)] at hs
      exact (n1 hs).elim
  · have : 384 ≤ cpCol (W.pc u' j) r' := by unfold cpCol; split_ifs <;> decide
    omega

/-- **An addition takes the product before it.** -/
theorem acc_from (hX : k.prog.Executes W.X.all W.H) (TN : Sums W) (NC : Counted W.X) (L : Lent W) {b : Access Loc W.E .unit} {v : Val} (wk : CWork W c x y e i0 t i n (.mma (192 * (n % 2)) (256, r16 r))) (h : W.H.ev e = .unit i0 b) (hop : b.op = .read .weak (.feed .acc) v) (hpc : W.pc t i ∈ mmaLs) (h0 : W.pc t i = 2223 → W.ρ t i 129441 ≠ 0) (hP : W.Posted t.1 n 5 r) (hy : AccOf k c n (r16 r) (k.own (.cell c x y))) (hrf : W.H.rf w (k.own (.cell c x y)) e) :
    ∃ (i' : Nat) (i1 : W.E) (b' : Access Loc W.E .unit) (m : Nat), i' < i ∧ W.pc t i' ∈ mmaLs ∧ W.rnd t i' = n + 1 ∧ (∀ j, i' < j → j < i → W.pc t j ∉ mmaLs) ∧ W.H.ev i1 = .own t (t, i') 0 (.issue (.mma (192 * (n % 2)) (256, r16 r))) ∧ W.H.ev w = .unit i1 b' ∧ b'.op = .write .weak m ∧ ∀ l, l ∈ b'.fp ↔ AccOf k c n (r16 r) l := by
  obtain ⟨i', a, i1, b', m, h1, h2, h3, h4, h6, h7, h8, h9, h10⟩ := acc_src hX TN NC wk h hop hpc h0 hP hy
  by_cases hwa : w = a
  · subst hwa; exact ⟨i', i1, b', m, h1, h2, h3, h4, h6, h7, h8, h9⟩
  have wa : CWork W c x y a i1 t i' n (.mma (192 * (n % 2)) (256, r16 r)) := ⟨⟨b', h7, (h9 _).2 hy, by rw [h8]; rfl⟩, h6, rfl, List.mem_append_left _ h2, h3, wk.pair⟩
  obtain ⟨hx, col⟩ := acc_col hy (wk.rows TN hP rfl)
  have ha1 : W.H.Writes a := by simp [Exec.Writes, Exec.acc?, h7, h8, Op.writes]
  have he1 : ¬W.H.Writes e := by simp [Exec.Writes, Exec.acc?, h, hop, Op.writes]
  have oa : W.H.operand? a = none := by simp [Exec.operand?, Exec.acc?, h7, h8, Op.operand?]
  have oe : W.H.operand? e = some .acc := by simp [Exec.operand?, Exec.acc?, h, hop, Op.operand?]
  obtain ⟨hU, hl, hW, hu, n1, n2⟩ := from_src hX TN NC L hx (by omega) wk.of.2.2.1 ⟨_, _, h⟩ wa.of.2.2.1 ⟨_, _, h7⟩ ha1 h10 (fun h' => he1 (h' ▸ ha1)) hrf hwa
  rcases put_of hU hl hW hu with ⟨u', j, n', r', i2, b2, m2, ww, g1, g2, g3, g4, g5, g6, -⟩ | ⟨u', j, n', r', i2, q0, ww, -, -, -, g5, -⟩
  · obtain rfl := wk.lane ww
    have ow : W.H.operand? w = none := by simp [Exec.operand?, Exec.acc?, g1, g2, Op.operand?]
    rcases Nat.lt_trichotomy n' n with hlt | rfl | hlt
    · exact (n2 (ww.later TN NC wa hlt (g6.trans col.1.symm))).elim
    · obtain rfl := posted_eq TN g3 hP
      rcases Nat.lt_trichotomy j i with hj | rfl | hj
      · rcases Nat.lt_trichotomy j i' with hj' | rfl | hj'
        · exact (n2 (ww.piped wa hj' (by rw [oa, ow]; simp [pipes]) nofun).reach).elim
        · exact ⟨j, i2, b2, m2, h1, h2, h3, h4, ww.issue, g1, g2, g5⟩
        · exact (h4 j hj' hj g4).elim
      · exact ((W.ha.time).2 _ _ _ hrf (.single (.inr (.inl ⟨wk.unit TN ww, he1, hW⟩)))).elim
      · exact (n1 (wk.piped ww hj (by rw [oe, ow]; simp [pipes]) nofun).reach).elim
    · exact (n1 (wk.later TN NC ww hlt (col.1.trans g6.symm))).elim
  · have : 384 ≤ cpCol (W.pc u' j) r' := by unfold cpCol; split_ifs <;> decide
    omega

/-- **A product takes its step's scales.** -/
theorem scale_from (hX : k.prog.Executes W.X.all W.H) (TN : Sums W) (NC : Counted W.X) (L : Lent W) {b : Access Loc W.E .unit} {v : Val} (wk : CWork W c x y e i0 t i n (.mma (192 * (n % 2)) (256, r16 r))) (h : W.H.ev e = .unit i0 b) (hop : b.op = .read .weak (.feed .tmem) v) (hpc : W.pc t i ∈ mmaLs) (hP : W.Posted t.1 n 5 r) (hin : ∃ a ∈ scA ++ scB (r16 r), x = a / 2 ^ 16 ∧ y = a % 2 ^ 16) (hr : r16 r ≤ 192) (hx : x < 128) (hrf : W.H.rf w (k.own (.cell c x y)) e) :
    ∃ (i' : Nat) (i1 q0 : W.E), i' < i ∧ W.pc t i' ∈ cpLs ∧ W.rnd t i' = n + 1 ∧ stp W t i' = stp W t i ∧ W.H.ev i1 = .own t (t, i') 0 (.issue (.tcCp true)) ∧ W.H.ev w = .unit i1 ⟨cpCells k c (x / 32) (cpCol (W.pc t i') r), .copy q0⟩ ∧ cpCol (W.pc t i') r ≤ y ∧ y < cpCol (W.pc t i') r + 4 := by
  obtain ⟨i', a, i1, q0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := scale_src hX TN NC wk h hop hpc hP hin hr hx
  by_cases hwa : w = a
  · subst hwa; exact ⟨i', i1, q0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  have rng : ∀ p r, 384 ≤ cpCol p r ∧ cpCol p r ≤ 392 := fun p r => by unfold cpCol; split_ifs <;> decide
  have r1 := rng (W.pc t i') r
  have ha1 : W.H.Writes a := by simp [Exec.Writes, Exec.acc?, h6, Op.writes]
  have he1 : ¬W.H.Writes e := by simp [Exec.Writes, Exec.acc?, h, hop, Op.writes]
  have oe : W.H.operand? e = some .tmem := by simp [Exec.operand?, Exec.acc?, h, hop, Op.operand?]
  have wa : CWork W c x y a i1 t i' n (.tcCp true) := ⟨⟨_, h6, in_cp (by omega) (by omega), rfl⟩, h5, rfl, List.mem_append_right _ h2, h3, wk.pair⟩
  obtain ⟨hU, hl, hW, hu, n1, n2⟩ := from_src hX TN NC L hx (by omega) wk.of.2.2.1 ⟨_, _, h⟩ wa.of.2.2.1 ⟨_, _, h6⟩ ha1 h9 (fun h' => he1 (h' ▸ ha1)) hrf hwa
  rcases put_of hU hl hW hu with ⟨u', j, n', r', i2, b2, m2, ww, -, -, -, -, -, -, g7⟩ | ⟨u', j, n', r', i2, q1, ww, g1, g2, g3, g4, g5⟩
  · omega
  · obtain rfl := wk.lane ww
    have ow : W.H.operand? w = none := by simp [Exec.operand?, Exec.acc?, g1, Op.operand?]
    rcases Nat.lt_trichotomy j i with hj | rfl | hj
    · have hle : stp W t j ≤ stp W t i := cntL_mono hj.le
      rcases Nat.lt_or_eq_of_le hle with hs | hs
      · exact (n2 (copy_step hX TN NC ww wa hx g1 h6 g2 g3 (by rw [h4]; exact hs)).reach).elim
      · obtain rfl := step_round ww wk hs
        obtain rfl := posted_eq TN g2 hP
        exact ⟨j, i2, q1, hj, g3, ww.rnd, hs, ww.issue, g1, g4, g5⟩
    · exact ((by decide : ∀ p ∈ cpLs, p ∉ mmaLs) _ g3 hpc).elim
    · exact (n1 (wk.piped ww hj (by rw [oe, ow]; simp [pipes]) nofun).reach).elim
end World
end Lachesis.MegaMoeEightGpus
