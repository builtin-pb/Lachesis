import Kernels.MegaMoeEightGpus.CellsI

/-! # Copies of scales, and any two uses of a cell -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i i' j n n' c x y r r' : Nat} {a b e e' i0 i1 : W.E}

/-- From a copy of scales on to the step's first product, in one piece. -/
theorem cp_on : (cpLs.all fun p => (List.range 24).any fun n0 => (Nat.beq (p + n0) 2223 || Nat.beq (p + n0) 2321) && (List.range n0).all fun j => decide (Warp.succs (p + j) (line (p + j)).1 (line (p + j)).2 = [p + j + 1]) && !(stLs 6 0).any (Nat.beq (p + j))) = true := by decide +kernel
/-- The cells of a copy that the step's products read. -/
theorem sc_in : ∀ q < 4, (∃ a ∈ scA, a / 2 ^ 16 = 32 * q ∧ a % 2 ^ 16 = 392 + q) ∧ (∃ a ∈ scB 16, a / 2 ^ 16 = 32 * q ∧ a % 2 ^ 16 = 384) ∧ ∃ a ∈ scB 144, a / 2 ^ 16 = 32 * q ∧ a % 2 ^ 16 = 388 := by decide +kernel
theorem scB_mono {n m : Nat} (h : n ≤ m) : ∀ a ∈ scB n, a ∈ scB m := fun a ha => by
  obtain ⟨p, h1, h2⟩ := List.mem_flatMap.1 ha
  obtain ⟨j, h3, rfl⟩ := List.mem_map.1 h2
  exact List.mem_flatMap.2 ⟨p, h1, List.mem_map.2 ⟨j, List.mem_range.2 (by have := List.mem_range.1 h3; omega), rfl⟩⟩

namespace World
/-- An access of a record's unit is an event once the record is done. -/
theorem unit_there (hx' : k.prog.Executes W.X.all W.H) {rc : Rec} (hr : (W.runs t)[i]? = some rc) {x : Ev Loc} {v0 : Nat} {un : List (Access Loc Nat .unit)} (hx : (rc.own[0]?).bind (·[v0]?) = some x) (hu : rc.unit[v0]? = some un) {b0 : Access Loc Nat .unit} (hb : b0 ∈ un) :
    ∃ (e i0 : W.E) (b : Access Loc W.E .unit), W.H.ev e = .unit i0 b ∧ W.H.ev i0 = .own t (t, i) 0 x ∧ b.fp = b0.fp ∧ (∀ s o v, b0.op = .read s o v → b.op = .read s o v) ∧ (∀ s m, b0.op = .write s m → b.op = .write s m) ∧ ∀ q, b0.op = .copy q → ∃ q', b.op = .copy q' := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hb
  obtain ⟨e, i0, b, h1, h2, name', h3⟩ := hx'.unit_event hr (u := v0) (j := j) (by rw [hu]; exact hj) ((own_of hr).2 hx)
  obtain ⟨fp, op⟩ := b
  obtain ⟨fp0, op0⟩ := b0
  injection h3 with h3 h4
  refine ⟨e, i0, _, h1, h2, h3, fun s o v h => ?_, fun s m h => ?_, fun q h => ?_⟩ <;> simp only at h h4 ⊢ <;> subst h <;> cases op <;> simp [Op.mapR] at h4 ⊢ <;> simp_all

/-- A step's products read each copy of scales that the step made: here its first, before anything of a later step. -/
theorem scale_mid (hx' : k.prog.Executes W.X.all W.H) (TN : Sums W) (NC : Counted W.X) {q : Nat} (hi : i < j) (hj : j < (W.runs t).length) (hp : W.Past t j) (hpc : W.pc t i ∈ cpLs) (hs : stp W t i < stp W t j) (hn : W.rnd t i = n + 1) (hP : W.Posted t.1 n 5 r) (hq : q < 4) (hc : ld t.1 = ld c) :
    ∃ (im : Nat) (e i0 : W.E) (l : Loc), i < im ∧ im < j ∧ W.H.In e l ∧ l ∈ cpCells k c q (cpCol (W.pc t i) r) ∧ (∃ o, W.H.ev i0 = .own t (t, im) 0 (.issue o) ∧ (∃ m s, o = .mma m s)) ∧ W.H.issueOf e = some i0 ∧ W.H.operand? e = some .tmem := by
  have T := W.way t
  have hil : i < (W.runs t).length := by omega
  obtain ⟨w6, hrk⟩ := solo_role hil (hp.mono hi.le) (List.mem_append_left _ (List.mem_append_right _ hpc))
  have hst : ∀ m, W.pc t m ∉ stLs 6 0 → stp W t (m + 1) = stp W t m := fun m h => by
    unfold stp; rw [w6, hrk]; simp only [cntL]; rw [ite_eq_right h, Nat.add_zero]
  obtain ⟨n0, -, hx⟩ := List.any_eq_true.1 (List.all_eq_true.1 cp_on _ hpc)
  rw [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at hx
  obtain ⟨hx1, hx2⟩ := hx
  have fwd : ∀ m ≤ n0, i + m < j ∧ W.pc t (i + m) = W.pc t i + m ∧ stp W t (i + m) = stp W t i := by
    intro m
    induction m with
    | zero => intro _; exact ⟨hi, rfl, rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have h4 := List.all_eq_true.1 hx2 m (List.mem_range.2 (by omega))
      rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false] at h4
      have h5 : stp W t (i + m + 1) = stp W t i := by
        rw [hst (i + m) fun h => h4.2 _ h (by rw [Nat.beq_eq]; exact h2.symm), h3]
      refine ⟨?_, ?_, h5⟩
      · by_contra hc
        obtain rfl : i + m + 1 = j := by omega
        omega
      · rcases T.goes (i := i + m) (by omega) with h7 | ⟨h7, -⟩
        · exact (T.goes_len (i := i + m + 1) (by omega) h7).elim
        · rw [show (W.st t (i + m)).pc = _ from h2, h4.1] at h7; exact List.mem_singleton.1 h7
  obtain ⟨f1, f2, f3⟩ := fwd n0 le_rfl
  have hn0 : n0 ≠ 0 := by
    rintro rfl
    exact (by decide : ∀ p ∈ cpLs, p ≠ 2223 ∧ p ≠ 2321) _ hpc |>.elim fun h1 h2 => by rcases hx1 with h | h <;> [exact h1 h; exact h2 h]
  have hm : W.pc t (i + n0) ∈ mmaLs := by rw [f2]; rcases hx1 with h | h <;> rw [h] <;> decide
  have hpm : W.Past t (i + n0) := hp.mono f1.le
  have hd : W.Done t (i + n0) := hp _ f1
  obtain ⟨rc, hr⟩ : ∃ rc, (W.runs t)[i + n0]? = some rc := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hv : Valid (env k t) (W.st t (i + n0)) rc (W.st t (i + n0 + 1)) := by
    rcases (W.nx hr).next with h | h
    · exact h
    · have := W.fine_all TN NC hr hd; rw [h.fail] at this; cases this
  obtain ⟨-, -, n', r', U, g1, g2, g5, -, -, g3, g4⟩ := prod_at TN hr hpm hv hm
  have e1 : n' = n := by
    have h1 : W.rnd t (i + n0) = W.rnd t i := cnt_idle (by omega) fun m m1 m2 => by
      rw [mm_K w6 hrk]
      have := (fwd (m - i) (by omega)).2.1
      rw [show i + (m - i) = m by omega] at this
      change W.pc t m ≠ _
      have := (by decide : ∀ p ∈ cpLs, 2100 ≤ p) _ hpc
      omega
    omega
  subst e1
  obtain rfl := posted_eq TN hP g2
  have hc2 : ld t.1 + (c - ld t.1) = c := by rw [hc]; unfold ld; omega
  have hh : c - ld t.1 < 2 := by rw [hc]; unfold ld; omega
  have gu := g4 _ hh
  rw [hc2] at gu
  subst g3
  obtain ⟨A, v, m1, l, m2, m3⟩ : ∃ A v, (⟨A, .read .weak (.feed .tmem) v⟩ : Access Loc Nat .unit) ∈ U (c - ld t.1) ∧ ∃ l ∈ A, l ∈ cpCells k c q (cpCol (W.pc t i) r) := by
    obtain ⟨s1, s2, s3⟩ := sc_in q hq
    have r1 : 16 ≤ r16 r := by unfold r16; omega
    by_cases c1 : W.pc t i = 2216 ∨ W.pc t i = 2315
    · obtain ⟨A, v, a1, a2⟩ := gu.a
      obtain ⟨a, b1, b2, b3⟩ := s1
      exact ⟨A, v, a1, _, (a2 _).2 ⟨a, b1, rfl⟩, mem_cpCells.2 ⟨0, by decide, q, hq, by rw [b2, b3]; unfold cpCol; rw [ite_eq_left c1]; rfl⟩⟩
    · obtain ⟨B, v, a1, a2⟩ := gu.b
      by_cases c2 : (W.pc t i = 2207 ∨ W.pc t i = 2306) ∧ 128 < r16 r
      · obtain ⟨a, b1, b2, b3⟩ := s3
        exact ⟨B, v, a1, _, (a2 _).2 ⟨a, scB_mono (by unfold r16 at c2 ⊢; omega) _ b1, rfl⟩, mem_cpCells.2 ⟨0, by decide, 0, by decide, by rw [b2, b3]; unfold cpCol; rw [ite_eq_right c1, ite_eq_left c2.1, ite_eq_left c2.2]; rfl⟩⟩
      · obtain ⟨a, b1, b2, b3⟩ := s2
        refine ⟨B, v, a1, _, (a2 _).2 ⟨a, scB_mono r1 _ b1, rfl⟩, mem_cpCells.2 ⟨0, by decide, 0, by decide, ?_⟩⟩
        rw [b2, b3]; unfold cpCol; rw [ite_eq_right c1]
        by_cases c3 : W.pc t i = 2207 ∨ W.pc t i = 2306
        · rw [ite_eq_left c3, ite_eq_right fun h => c2 ⟨c3, h⟩]; rfl
        · rw [ite_eq_right c3]; rfl
  obtain ⟨e, i0, b, k1, k2, k3, k4, -, -⟩ := unit_there hx' hr (v0 := c - ld t.1) (x := .issue (.mma (192 * (n' % 2)) (256, r16 r))) (by simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, List.getElem?_range hh, Option.map_some]) (un := U (c - ld t.1)) (by rw [List.getElem?_map, List.getElem?_range hh]; rfl) m1
  refine ⟨i + n0, e, i0, l, by omega, f1, (by obtain ⟨_, _, _, _, rfl⟩ := mem_cpCells.1 m3; exact (unit_cell k1).2 (by rw [k3]; exact m2)), m3, ⟨_, k2, _, _, rfl⟩, by simp [Exec.issueOf, k1], ?_⟩
  simp [Exec.operand?, Exec.acc?, k1, k4 _ _ _ rfl, Op.operand?]

/-- Of two copies of scales the one of the earlier step comes first. -/
theorem copy_step (hx' : k.prog.Executes W.X.all W.H) (TN : Sums W) (NC : Counted W.X) {q0 q1 : W.E} {q col : Nat} (w : CWork W c x y a i0 t i n (.tcCp true)) (w' : CWork W c x y b i1 t j n' (.tcCp true)) (hx : x < 128)
    (h : W.H.ev a = .unit i0 ⟨cpCells k c (x / 32) (cpCol (W.pc t i) r), .copy q0⟩) (h' : W.H.ev b = .unit i1 ⟨cpCells k c q col, .copy q1⟩) (hP : W.Posted t.1 n 5 r) (hpc : W.pc t i ∈ cpLs) (hs : stp W t i < stp W t j) : W.H.BasePath a b := by
  have hij : i < j := by
    by_contra hc
    have : stp W t j ≤ stp W t i := cntL_mono (by omega)
    omega
  have oa : W.H.operand? a = none := by simp [Exec.operand?, Exec.acc?, h, Op.operand?]
  have ob : W.H.operand? b = none := by simp [Exec.operand?, Exec.acc?, h', Op.operand?]
  obtain ⟨im, e, i2, l, a1, a2, a3, a4, ⟨o, a5, m, s, rfl⟩, a6, a7⟩ := scale_mid hx' TN NC hij (in_runs w'.issue) (past_of w'.issue) hpc hs w.rnd hP (show x / 32 < 4 by omega) w.pair
  have ia : W.H.Issued a i0 (.tcCp true) := ⟨w.of.1, by simp [Exec.asyncOp, w.issue]⟩
  have ib : W.H.Issued b i1 (.tcCp true) := ⟨w'.of.1, by simp [Exec.asyncOp, w'.issue]⟩
  have ie : W.H.Issued e i2 (.mma m s) := ⟨a6, by simp [Exec.asyncOp, a5]⟩
  have p1 : W.H.Pipe a e := ⟨i0, i2, _, _, ia, ie, po w.issue a5 (.inl a1), by rw [oa, a7]; rfl, fun _ => ⟨l, by obtain ⟨_, _, _, _, rfl⟩ := mem_cpCells.1 a4; exact (unit_cell h).2 a4, a3⟩⟩
  have p2 : W.H.Pipe e b := ⟨i2, i1, _, _, ie, ib, po a5 w'.issue (.inl a2), by rw [a7, ob]; rfl, nofun⟩
  exact p1.base.trans p2.base

/-- Works of one step are of one round. -/
theorem step_round {o o' : AsyncOp} {x' y' : Nat} (w : CWork W c x y a i0 t i n o) (w' : CWork W c x' y' b i1 t j n' o') (hs : stp W t i = stp W t j) : n = n' := by
  obtain ⟨m0, x0, -, a2, a3, a4, -⟩ := mat_step (in_runs w.issue) (past_of w.issue) w.pc
  obtain ⟨m1, x1, -, b2, b3, b4, -⟩ := mat_step (in_runs w'.issue) (past_of w'.issue) w'.pc
  have h1 := w.rnd; have h2 := w'.rnd
  obtain rfl : m0 = n := by omega
  obtain rfl : m1 = n' := by omega
  have k1 : begins W t.1 (m0 + 1) = begins W t.1 m0 + lenAt W t.1 m0 := rfl
  have k2 : begins W t.1 (m1 + 1) = begins W t.1 m1 + lenAt W t.1 m1 := rfl
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have : begins W t.1 (m0 + 1) ≤ begins W t.1 m1 := steps_mono h
    split at a3 <;> split at b3 <;> omega
  · have : begins W t.1 (m1 + 1) ≤ begins W t.1 m0 := steps_mono h
    split at a3 <;> split at b3 <;> omega

/-- The order of two copies of scales into one cell, the first before the second: a step between them, or they are of one step and write the same. -/
theorem copy_lt (hx' : k.prog.Executes W.X.all W.H) (TN : Sums W) (NC : Counted W.X) (L : Lent W) {q0 q1 : W.E} (w : CWork W c x y a i0 t i n (.tcCp true)) (w' : CWork W c x y b i1 t j n' (.tcCp true)) (hij : i < j) (hx : x < 128)
    (h : W.H.ev a = .unit i0 ⟨cpCells k c (x / 32) (cpCol (W.pc t i) r), .copy q0⟩) (h' : W.H.ev b = .unit i1 ⟨cpCells k c (x / 32) (cpCol (W.pc t j) r'), .copy q1⟩) (hP : W.Posted t.1 n 5 r) (hP' : W.Posted t.1 n' 5 r') (hpc : W.pc t i ∈ cpLs) (hpc' : W.pc t j ∈ cpLs)
    (hy : cpCol (W.pc t i) r ≤ y ∧ y < cpCol (W.pc t i) r + 4) (hy' : cpCol (W.pc t j) r' ≤ y ∧ y < cpCol (W.pc t j) r' + 4) : W.H.BasePath a b ∨ W.H.SameWrite a b := by
  have hi := in_runs w.issue
  have hj := in_runs w'.issue
  have hp := past_of w.issue
  have hq := past_of w'.issue
  have hle : stp W t i ≤ stp W t j := cntL_mono hij.le
  rcases Nat.lt_or_eq_of_le hle with hs | hs
  · exact .inl (copy_step hx' TN NC w w' hx h h' hP hpc hs)
  · right
    obtain ⟨w6, hrk⟩ := solo_role hi hp (List.mem_append_left _ w.pc)
    obtain ⟨m1, x1, q', b2, b3, b4, -, -, -, bq, b5, b6, b7, b8, b9⟩ := mat_step hj hq w'.pc
    have en : n = n' := step_round w w' hs
    subst en
    obtain rfl := posted_eq TN hP hP'
    have c1 : j - (W.pc t j - q') ≤ i := by
      by_contra hc
      have : stp W t i ≤ stp W t (j - (W.pc t j - q')) := cntL_mono (by omega)
      omega
    have c2 := b9 i c1 hij.le
    have c3 := b9 j (by omega) le_rfl
    -- both are in one half of the loop
    have c4 : ¬(W.pc t i < 2280 ∧ 2280 < W.pc t j) := fun ⟨h1, h2⟩ => by
      have h3 := b9 (i + (2280 - W.pc t i)) (by omega) (by omega)
      have h4 : W.pc t (i + (2280 - W.pc t i)) = 2280 := by omega
      have h5 : stp W t (i + (2280 - W.pc t i) + 1) = stp W t (i + (2280 - W.pc t i)) + 1 := by
        unfold stp; rw [w6, hrk]; simp only [cntL]
        rw [ite_eq_left (by rw [show (W.st t (i + (2280 - W.pc t i))).pc = 2280 from h4]; decide)]
      have h6 : stp W t i ≤ stp W t (i + (2280 - W.pc t i)) := cntL_mono (by omega)
      have h7 : stp W t (i + (2280 - W.pc t i) + 1) ≤ stp W t j := cntL_mono (by omega)
      omega
    have key : ∀ p ∈ cpLs, ∀ p' ∈ cpLs, p < p' → ¬(p < 2280 ∧ 2280 < p') → (p = 2201 ∧ p' = 2207 ∨ p = 2300 ∧ p' = 2306) ∨ (p' = 2216 ∨ p' = 2315) ∧ ¬(p = 2216 ∨ p = 2315) := by decide
    rcases key _ hpc _ hpc' (by omega) c4 with h1 | ⟨h1, h2⟩
    swap
    · exfalso
      have e1 : cpCol (W.pc t j) r = 392 := by unfold cpCol; rw [ite_eq_left h1]
      have e2 : cpCol (W.pc t i) r ≤ 388 := by unfold cpCol; rw [ite_eq_right h2]; split <;> [(split <;> omega); omega]
      omega
    have e1 : cpCol (W.pc t i) r = 384 := by rcases h1 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> rfl
    have e2 : cpCol (W.pc t j) r = if 128 < r16 r then 388 else 384 := by rcases h1 with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> rfl
    have h3 : ¬128 < r16 r := fun h3 => by rw [ite_eq_left h3] at e2; omega
    rw [ite_eq_right h3] at e2
    obtain ⟨n2, k1, k2, -⟩ := mat_rows TN w6 hrk hi.le hp ((by decide : ∀ p ∈ cpLs, 2110 ≤ p ∧ p < 2377) _ hpc)
    have en : n2 = n := by have := w.rnd; omega
    subst en
    obtain rfl := posted_eq TN hP k2
    obtain ⟨g1, m, g2⟩ := copies_same TN L h (by omega) w.issue hpc h' w'.issue hpc' hs (by
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, h2, by omega⟩
      · exact .inr ⟨h1, h2, by omega⟩) h3
    exact ⟨⟨by simp [Exec.Writes, Exec.acc?, h, Op.writes], by simp [Exec.Reads, Exec.acc?, h, Op.reads]⟩, ⟨by simp [Exec.Writes, Exec.acc?, h', Op.writes], by simp [Exec.Reads, Exec.acc?, h', Op.reads]⟩, by rw [cells_fp h fun l hl => by obtain ⟨_, _, _, _, e⟩ := mem_cpCells.1 hl; exact ⟨_, _, _, e⟩, cells_fp h' fun l hl => by obtain ⟨_, _, _, _, e⟩ := mem_cpCells.1 hl; exact ⟨_, _, _, e⟩]; simp only [e1, e2], g1, by rw [g2]⟩

/-- One event grants a pair's cells. -/
theorem cells_one {b' b1 : Access Loc Empty .thread} (h : W.H.ev e = .own t (t, i) 3 (.acc b')) (h1 : W.pc t i = 146) (h2 : ln t = 0) (h3 : rk t = 0) (h' : W.H.ev e' = .own u (u, i') 3 (.acc b1)) (h1' : W.pc u i' = 146) (h2' : ln u = 0) (h3' : rk u = 0) (hc : ld t.1 = ld u.1)
    (hm : k.own (.cell c x y) ∈ b'.fp) (hm' : k.own (.cell c x y) ∈ b1.fp) : e = e' := by
  obtain rfl := lead_is (warp146 (in_runs h) (past_of h) h1) (warp146 (in_runs h') (past_of h') h1') h2 h2' hc (h3.trans h3'.symm)
  obtain rfl := once146 (in_runs h) (in_runs h') h1 h1'
  exact alloc_once h h' h1 (by intro _ _ _ _ h; rw [h] at hm; cases List.mem_singleton.1 hm) (by intro _ _ _ _ h; rw [h] at hm'; cases List.mem_singleton.1 hm')

/-- **Any two uses of a cell, one a write, are in order, or write the same.** -/
theorem cell_order (hx' : k.prog.Executes W.X.all W.H) (TN : Sums W) (NC : Counted W.X) (L : Lent W) (hx : x < 128) (hy : y < 512) (ha : CU W c x y a) (hb : CU W c x y b) (hla : W.H.In a (k.own (.cell c x y))) (hlb : W.H.In b (k.own (.cell c x y))) (hw : W.H.Writes a) (hne : a ≠ b) (hu : W.H.SameUnit a b → (W.H.operand? b).any (· != .acc)) :
    W.H.BaseCause a b ∨ W.H.BaseCause b a ∨ W.H.SameWrite a b := by
  have unit : ∀ {e : W.E}, CU W c x y e → (∃ i0 b, W.H.ev e = .unit i0 b) ∨ (∃ (t : Thread k) (i : Nat) (v : Val) (cs : List Loc), W.H.ev e = .own t (t, i) 3 (.acc ⟨cs, .rmw .weak (.alloc 0 16) none v⟩) ∧ W.pc t i = 146 ∧ ln t = 0 ∧ rk t = 0 ∧ ld t.1 = ld c ∧ k.own (.cell c x y) ∈ cs) ∨
      ∃ (t : Thread k) (i : Nat) (v : Val) (cs : List Loc), W.H.ev e = .own t (t, i) 2 (.acc ⟨cs, .rmw .weak (.dealloc (rk t) 0 16) none v⟩) ∧ W.pc t i = 5771 ∧ ln t = 0 ∧ t.1.val = c ∧ k.own (.cell c x y) ∈ cs := fun h => by
    cases h with
    | grant h hpc h0 hr hc hcs => exact .inr (.inl ⟨_, _, _, _, h, hpc, h0, hr, hc, (hcs _).2 (by
      have h2 : c = ld c ∨ c = ld c + 1 := by unfold ld; omega
      exact h2.imp (fun e => ⟨x, hx, y, hy, by rw [← e]⟩) fun e => ⟨x, hx, y, hy, by rw [← e]⟩)⟩)
    | free h hpc h0 hc hcs => exact .inr (.inr ⟨_, _, _, _, h, hpc, h0, hc, (hcs _).2 ⟨x, hx, y, hy, rfl⟩⟩)
    | load h | prod h | scal h | copy h => exact .inl ⟨_, _, h⟩
  rcases unit ha with ua | ⟨t, i, v, cs, h1, h2, h3, h4, h5, h6⟩ | ⟨t, i, v, cs, h1, h2, h3, h4, h5⟩
  · rcases unit hb with ub | ⟨u, j, v', cs', g1, g2, g3, g4, g5, g6⟩ | ⟨u, j, v', cs', g1, g2, g3, g4, g5⟩
    · have col : ∀ {n m : Nat}, m ≤ 192 → AccOf k c n m (k.own (.cell c x y)) → n % 2 = y / 192 ∧ y < 384 := fun {n m} hm ⟨_, _, y', h1, h2⟩ => by
        have h2 := (Prod.mk.inj h2).2
        injection h2 with _ _ h2
        have := Nat.mod_lt n (show 0 < 2 by decide)
        omega
      rcases work_of ha hla ua with ⟨t, i, n, r, kd, i0, v, k1, -⟩ | ⟨t, i, n, r, i0, b0, w, h1, h2, h3, h4, ⟨h5, h6⟩ | ⟨h5, v, h6⟩⟩ | ⟨t, i, n, r, i0, q0, w, h1, h2, h3, h4, h5⟩
      · simp [Exec.Writes, Exec.acc?, k1, Op.writes] at hw
      · -- a product's write
        obtain ⟨m, h6⟩ : ∃ m, b0.op = .write .weak m := h6.resolve_right fun ⟨v, h⟩ => by simp [Exec.Writes, Exec.acc?, h1, h, Op.writes] at hw
        obtain ⟨c1, c2⟩ := col h4 h5
        have oa : W.H.operand? a = none := by simp [Exec.operand?, Exec.acc?, h1, h6, Op.operand?]
        rcases work_of hb hlb ub with ⟨t', i', n', r', kd, i1, v, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ | ⟨t', i', n', r', i1, b1, w', g1, g2, g3, g4, ⟨g5, g6⟩ | ⟨g5, v, g6⟩⟩ | ⟨t', i', n', r', i1, q1, w', g1, g2, g3, g4, g5⟩
        · have := load_work TN NC k1 k2 k3 k4 k5 k6 w ((col k9 k10).1.trans c1.symm)
          split at this
          · exact .inl this
          · exact .inr (.inl this)
        · obtain rfl := w.lane w'
          obtain ⟨d1, d2⟩ := col g4 g5
          have ob : W.H.operand? b = none ∨ W.H.operand? b = some .acc := by
            rcases g6 with ⟨_, g6⟩ | ⟨_, g6⟩
            · exact .inl (by simp [Exec.operand?, Exec.acc?, g1, g6, Op.operand?])
            · exact .inr (by simp [Exec.operand?, Exec.acc?, g1, g6, Op.operand?])
          rcases Nat.lt_trichotomy n n' with h | h | h
          · exact .inl (w.later TN NC w' h (c1.trans d1.symm))
          · subst h
            obtain rfl := posted_eq TN h2 g2
            rcases Nat.lt_trichotomy i i' with h | h | h
            · exact .inl (w.piped w' h (by rw [oa]; rcases ob with ob | ob <;> rw [ob] <;> simp [pipes]) nofun).reach
            · subst h
              have := hu (w.unit TN w')
              rcases ob with ob | ob <;> rw [ob] at this <;> simp at this
            · exact .inr (.inl (w'.piped w h (by rw [oa]; rcases ob with ob | ob <;> rw [ob] <;> simp [pipes]) nofun).reach)
          · exact .inr (.inl (w'.later TN NC w h (d1.trans c1.symm)))
        · omega
        · have : 384 ≤ cpCol (W.pc t' i') r' := by unfold cpCol; split_ifs <;> decide
          omega
      · simp [Exec.Writes, Exec.acc?, h1, h6, Op.writes] at hw
      · -- a copy of scales
        have hge : ∀ p r, 384 ≤ cpCol p r := fun p r => by unfold cpCol; split_ifs <;> decide
        have hy1 := hge (W.pc t i) r
        have oa : W.H.operand? a = none := by simp [Exec.operand?, Exec.acc?, h1, Op.operand?]
        rcases work_of hb hlb ub with ⟨t', i', n', r', kd, i1, v, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ | ⟨t', i', n', r', i1, b1, w', g1, g2, g3, g4, ⟨g5, g6⟩ | ⟨g5, v, g6⟩⟩ | ⟨t', i', n', r', i1, q1, w', g1, g2, g3, g4, g5⟩
        · have := (col k9 k10).2; omega
        · have := (col g4 g5).2; omega
        · obtain rfl := w.lane w'
          have ob : W.H.operand? b = some .tmem := by simp [Exec.operand?, Exec.acc?, g1, g6, Op.operand?]
          rcases Nat.lt_trichotomy i i' with h | h | h
          · exact .inl (w.piped w' h (by rw [oa, ob]; rfl) fun _ => ⟨_, hla, hlb⟩).reach
          · subst h; exact ((by decide : ∀ p ∈ cpLs, p ∉ mmaLs) _ h3 g3).elim
          · exact .inr (.inl (w'.piped w h (by rw [oa, ob]; rfl) nofun).reach)
        · obtain rfl := w.lane w'
          rcases Nat.lt_trichotomy i i' with h | h | h
          · rcases copy_lt hx' TN NC L w w' h hx h1 g1 h2 g2 h3 g3 h5 g5 with h | h
            · exact .inl h.reach
            · exact .inr (.inr h)
          · subst h; have := hu (w.unit TN w'); simp [Exec.operand?, Exec.acc?, g1, Op.operand?] at this
          · rcases copy_lt hx' TN NC L w' w h hx g1 h1 g2 h2 g3 h3 g5 h5 with h | h
            · exact .inr (.inl h.reach)
            · exact .inr (.inr h.symm)
    · exact .inr (.inl (grant_first TN NC g1 g2 g5 ha hla ua))
    · exact .inl (free_last TN NC L g1 g2 (free_alloc g1) g4 ha hla ua)
  · rcases unit hb with ub | ⟨u, j, v', cs', g1, g2, g3, g4, g5, g6⟩ | ⟨u, j, v', cs', g1, g2, g3, g4, g5⟩
    · exact .inl (grant_first TN NC h1 h2 h5 hb hlb ub)
    · exact absurd (cells_one h1 h2 h3 h4 g1 g2 g3 g4 (h5.trans g5.symm) h6 g6) hne
    · exact .inl (grant_free h1 h2 g1 g2 (free_alloc g1) (by rw [h5, g4]))
  · rcases unit hb with ub | ⟨u, j, v', cs', g1, g2, g3, g4, g5, g6⟩ | ⟨u, j, v', cs', g1, g2, g3, g4, g5⟩
    · exact .inr (.inl (free_last TN NC L h1 h2 (free_alloc h1) h4 hb hlb ub))
    · exact .inr (.inl (grant_free g1 g2 h1 h2 (free_alloc h1) (by rw [g5, h4])))
    · exact absurd (free_same h1 h2 h3 h4 h5 g1 g2 g3 g4 g5) hne
end World
end Lachesis.MegaMoeEightGpus
