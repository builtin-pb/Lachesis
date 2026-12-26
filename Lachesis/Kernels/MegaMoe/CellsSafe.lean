import Kernels.MegaMoe.CellsFeed

/-! # The cells of Tensor Memory are safe -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t u : Thread k} {i i' j n n' c x y r r' : Nat} {a b e e' f g i0 w : W.E}

namespace World

/-- A unit's access of a cell goes the common way. -/
theorem cell_proxy (h : CU W c x y e) (hl : W.H.In e (.cell c x y)) : W.H.proxy e = .generic := by
  have unit : ∀ {i0 : W.E} {b : Access Loc W.E .unit}, W.H.ev e = .unit i0 b → (∀ m, b.op.operand? ≠ some (.map m)) → W.H.proxy e = .generic := fun {i0 b} h1 h2 => by
    have h3 : .cell c x y ∈ b.fp := by simpa only [Exec.In, Exec.fp, h1] using hl
    unfold Exec.proxy; rw [h1]
    have h4 : (b.fp.all (W.H.space · != .tmem)) = false := by
      rw [Bool.eq_false_iff]; intro h
      have := List.all_eq_true.1 h _ h3
      rw [(res_cell W c x y).1] at this; cases this
    dsimp only
    rw [h4, Bool.and_false]
    split
    · rename_i h5
      exfalso
      cases ho : b.op.operand? with
      | none => rw [ho] at h5; simp at h5
      | some o => rw [ho] at h5; cases o <;> simp at h5; exact h2 _ ho
    · rfl
  cases h with
  | grant h => exact proxy_own h (by simp)
  | free h => exact proxy_own h (by simp)
  | load h => exact unit h (by simp [Op.operand?])
  | prod h _ _ _ _ _ _ _ _ _ _ hop => exact unit h (by rcases hop with ⟨_, h⟩ | ⟨-, _, h⟩ <;> rw [h] <;> simp [Op.operand?])
  | scal h _ _ _ _ _ _ _ _ _ _ hop => exact unit h (by obtain ⟨_, h⟩ := hop; rw [h]; simp [Op.operand?])
  | copy h => exact unit h (by simp [Op.operand?])

/-- What is written to a cell, but for the grant and the free, is a number. -/
theorem cell_num (TN : Totals W N) (L : Lent W) (h : CU W c x y e) (hx : x < 128) (hw : W.H.Writes e) (hu : ∃ i0 b, W.H.ev e = .unit i0 b) : ∃ n, W.H.wv e = .num n := by
  cases h with
  | grant h => obtain ⟨_, _, h'⟩ := hu; rw [h] at h'; cases h'
  | free h => obtain ⟨_, _, h'⟩ := hu; rw [h] at h'; cases h'
  | load h => simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw
  | prod h _ _ _ _ _ _ _ _ _ _ hop =>
    rcases hop with ⟨m, h1⟩ | ⟨-, v, h1⟩
    · exact ⟨m, by simp [Exec.wv, Exec.acc?, h, h1]⟩
    · simp [Exec.Writes, Exec.acc?, h, h1, Op.writes] at hw
  | scal h _ _ _ _ _ _ _ _ _ _ hop => obtain ⟨v, h1⟩ := hop; simp [Exec.Writes, Exec.acc?, h, h1, Op.writes] at hw
  | copy h h0 _ _ _ hpc => exact copy_num TN L h (by omega) h0 hpc

/-- **Each read of a cell by a unit has a write before it.** -/
theorem cell_src (TN : Totals W N) (h : CU W c x y e) (hl : W.H.In e (.cell c x y)) (hx : x < 128) (hr : W.H.Reads e) (hu : ∃ i0 b, W.H.ev e = .unit i0 b) : ∃ a, W.H.Writes a ∧ W.H.In a (.cell c x y) ∧ (∃ i0 b, W.H.ev a = .unit i0 b) ∧ a ≠ e ∧ W.H.BaseCause a e := by
  have r240 : ∀ {r}, r ≤ 240 → r16 r ≤ 240 := fun h => by unfold r16; omega
  have key : ∀ {a : W.E}, W.H.Writes a → ¬W.H.Writes e → a ≠ e := fun h1 h2 h3 => h2 (h3 ▸ h1)
  cases h with
  | grant h => obtain ⟨_, _, h'⟩ := hu; rw [h] at h'; cases h'
  | free h => obtain ⟨_, _, h'⟩ := hu; rw [h] at h'; cases h'
  | load h h0 hc hw hpc hn hP hr' hk hk0 hy =>
    obtain ⟨u, i', a, i1, b, m, -, -, -, -, -, -, h1, h2, h3, h4⟩ := load_src TN h h0 hc hw hpc hn hP hy
    have hwa : W.H.Writes a := by simp [Exec.Writes, Exec.acc?, h1, h2, Op.writes]
    exact ⟨a, hwa, by simp only [Exec.In, Exec.fp, h1]; exact (h3 _).2 hy, ⟨_, _, h1⟩, key hwa (by simp [Exec.Writes, Exec.acc?, h, Op.writes]), h4⟩
  | prod h h0 hw hrk hc hpc hn hP hr' hfp hy hop =>
    rcases hop with ⟨m, h1⟩ | ⟨h5, v, h1⟩
    · simp [Exec.Reads, Exec.acc?, h, h1, Op.reads] at hr
    · obtain ⟨i', a, i1, b', m, -, -, -, -, -, h2, h3, h4, h6⟩ := acc_src TN ⟨⟨_, h, (hfp _).2 hy, by rw [h1]; rfl⟩, h0, rfl, List.mem_append_left _ hpc, hn, hc⟩ h h1 hpc h5 hP hy
      have hwa : W.H.Writes a := by simp [Exec.Writes, Exec.acc?, h2, h3, Op.writes]
      exact ⟨a, hwa, by simp only [Exec.In, Exec.fp, h2]; exact (h4 _).2 hy, ⟨_, _, h2⟩, key hwa (by simp [Exec.Writes, Exec.acc?, h, h1, Op.writes]), h6⟩
  | @scal t i n r i0 b h h0 hw hrk hc hpc hn hP hr' hy hin hop =>
    obtain ⟨v, h1⟩ := hop
    obtain ⟨i', a, i1, q0, -, -, -, -, -, h2, h3, h4, h5⟩ := scale_src TN ⟨⟨_, h, by simpa only [Exec.In, Exec.fp, h] using hl, by rw [h1]; rfl⟩, h0, rfl, List.mem_append_left _ hpc, hn, hc⟩ h h1 hpc hP hin (r240 hr'.2) hx
    have hwa : W.H.Writes a := by simp [Exec.Writes, Exec.acc?, h2, Op.writes]
    exact ⟨a, hwa, by simp only [Exec.In, Exec.fp, h2]; exact mem_cpCells.2 ⟨x % 32, Nat.mod_lt _ (by decide), y - cpCol (W.pc t i') r, by omega, by congr 1 <;> omega⟩, ⟨_, _, h2⟩, key hwa (by simp [Exec.Writes, Exec.acc?, h, h1, Op.writes]), h5⟩
  | copy h => simp [Exec.Reads, Exec.acc?, h, Op.reads] at hr

theorem unit_or (h : CU W c x y e) : (∃ i0 b, W.H.ev e = .unit i0 b) ∨ (∃ (t : Thread k) (i : Nat) (v : Val) (cs : List Loc), W.H.ev e = .own t (t, i) 3 (.acc ⟨cs, .rmw .weak (.alloc 0 16) none v⟩) ∧ W.pc t i = 146 ∧ ln t = 0 ∧ rk t = 0 ∧ ld t.1 = ld c ∧ ∀ l, l ∈ cs ↔ CellOf (ld c) l ∨ CellOf (ld c + 1) l) ∨
    ∃ (t : Thread k) (i : Nat) (v : Val) (cs : List Loc), W.H.ev e = .own t (t, i) 2 (.acc ⟨cs, .rmw .weak (.dealloc (rk t) 0 16) none v⟩) ∧ W.pc t i = 5399 ∧ ln t = 0 ∧ t.1.val = c ∧ ∀ l, l ∈ cs ↔ CellOf c l := by
  cases h with
  | grant h hpc h0 hr hc hcs => exact .inr (.inl ⟨_, _, _, _, h, hpc, h0, hr, hc, hcs⟩)
  | free h hpc h0 hc hcs => exact .inr (.inr ⟨_, _, _, _, h, hpc, h0, hc, hcs⟩)
  | load h | prod h | scal h | copy h => exact .inl ⟨_, _, h⟩

theorem cell_init (hl : W.H.In w (.cell c x y)) (hi : W.H.IsInit w) : W.H.wv w = .unheld := by
  obtain ⟨l', z, hz⟩ := hi
  simp only [Exec.In, Exec.fp, hz, List.mem_singleton] at hl; subst hl
  simp only [Exec.wv, hz, W.he.initial_value hz]; rfl

/-- **The grant finds the cells held by nobody.** -/
theorem grant_unheld (TN : Totals W N) {v : Val} {cs : List Loc} (h : W.H.ev e = .own t (t, i) 3 (.acc ⟨cs, .rmw .weak (.alloc 0 16) none v⟩)) (hpc : W.pc t i = 146) (h0 : ln t = 0) (hr : rk t = 0) (hc : ld t.1 = ld c) (hcs : ∀ l, l ∈ cs ↔ CellOf (ld c) l ∨ CellOf (ld c + 1) l) : v = .unheld := by
  have hin : ∀ {l}, W.H.In e l → ∃ c' x y, ld c' = ld c ∧ x < 128 ∧ y < 512 ∧ l = .cell c' x y := fun {l} hl => by
    have hl : l ∈ cs := by simpa [Exec.In, Exec.fp, h, Ev.fp] using hl
    rcases (hcs l).1 hl with ⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩
    · exact ⟨_, x, y, by unfold ld; omega, hx, hy, rfl⟩
    · exact ⟨_, x, y, by unfold ld; omega, hx, hy, rfl⟩
  have hv : W.H.rv e = .unheld := W.ha.read_initial (r := e) (by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR]) (not_init_own h) ⟨.cell (ld c) 0 0, by simp only [Exec.In, Exec.fp, h, Ev.fp]; exact (hcs _).2 (.inl ⟨0, by decide, 0, by decide, rfl⟩)⟩ rfl
    (fun {y l} hy hl hl' => by
      obtain ⟨c', x, y', -, -, -, rfl⟩ := hin hl'
      exact cell_init hl hy)
    (fun {y l} hw hy hl hl' hne => by
      obtain ⟨c', x, y', hc', hx, hy', rfl⟩ := hin hl'
      have hU := cell_use TN hl hy hx hy'
      suffices hb : W.H.BaseCause e y from hb.cause hne.symm (proxy_own h (by simp)) (cell_proxy hU hl)
      rcases unit_or hU with hu | ⟨u, j, v', cs', g1, g2, g3, g4, g5, -⟩ | ⟨u, j, v', cs', g1, g2, g3, g4, -⟩
      · exact cell_grant_first TN h hpc (hc.trans hc'.symm) hU hl hu
      · exact absurd (grant_one (by omega) h hpc h0 hr g1 g2 g3 g4 (by rw [hc, g5, hc'])).symm hne
      · exact grant_free h hpc g1 g2 (free_alloc g1 rfl) (by rw [hc, g4, hc']))
  simpa [Exec.rv, Exec.acc?, h, Op.mapR, Op.rv?] using hv

/-- The grant of a cell, before anything done to it by a unit or the free. -/
theorem cell_granted (TN : Totals W N) {y0 : Ev Loc} (he : W.H.ev e = .own t (t, i) j y0) (h2 : 242 ≤ W.pc t i) (hc : ld t.1 = ld c) (hx : x < 128) (hy : y < 512) :
    ∃ (g : W.E) (u : Thread k) (i' : Nat) (v : Val) (cs : List Loc), W.H.ev g = .own u (u, i') 3 (.acc ⟨cs, .rmw .weak (.alloc 0 16) none v⟩) ∧ W.pc u i' = 146 ∧ ld u.1 = ld c ∧ .cell c x y ∈ cs := by
  obtain ⟨u, i0, v0, v2, cs, g0, g2, a1, a2, a3, a6, a7, a8⟩ := granted he h2
  refine ⟨g2, u, i0, v2, cs, a7, a3, by rw [a1, ← hc]; unfold ld; omega, (a8 _).2 ?_⟩
  have : c = ld t.1 ∨ c = ld t.1 + 1 := by rw [hc]; unfold ld; omega
  exact this.imp (fun h => ⟨x, hx, y, hy, by rw [← h]⟩) fun h => ⟨x, hx, y, hy, by rw [← h]⟩

/-- **The free finds numbers.** -/
theorem free_num (TN : Totals W N) (L : Lent W) {v : Val} {cs : List Loc} (h : W.H.ev e = .own t (t, i) 2 (.acc ⟨cs, .rmw .weak (.dealloc (rk t) 0 16) none v⟩)) (hpc : W.pc t i = 5399) (h0 : ln t = 0) (hc : t.1.val = c) (hcs : ∀ l, l ∈ cs ↔ CellOf c l) : ∃ n, v = .num n := by
  have hr : W.H.Reads e := by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR]
  have hrv : W.H.rv e = v := by simp [Exec.rv, Exec.acc?, h, Op.mapR, Op.rv?]
  rw [← hrv]
  refine (W.ha.wf.rv_wf e hr).number fun w l hrf => ?_
  obtain ⟨hw, -, hwl, hel⟩ := W.ha.wf.rf_wf _ _ _ hrf
  have hel' : l ∈ cs := by simpa [Exec.In, Exec.fp, h, Ev.fp] using hel
  obtain ⟨x, hx, y, hy, rfl⟩ := (hcs l).1 hel'
  by_cases hi : W.H.IsInit w
  · exfalso
    obtain ⟨g, u, i', v', cs', g1, g2, g3, g4⟩ := cell_granted (c := c) TN h (by rw [hpc]; decide) (by rw [hc]) hx hy
    have hne : g ≠ e := by rintro rfl; have := g1.symm.trans h; simp at this
    exact W.ha.no_read_init hrf hi (x := g) (by simp [Exec.Writes, Exec.acc?, g1, Op.writes, Op.mapR]) (by simpa [Exec.In, Exec.fp, g1, Ev.fp] using g4) (not_init_own g1) hne ((grant_free g1 g2 h hpc (free_alloc h rfl) (by rw [g3, hc])).cause hne (proxy_own g1 (by simp)) (proxy_own h (by simp)))
  · have hU := cell_use TN hwl hi hx hy
    rcases unit_or hU with hu | ⟨u, j, v', cs', g1, g2, g3, g4, g5, g6⟩ | ⟨u, j, v', cs', g1, g2, g3, g4, g6⟩
    · obtain ⟨n, hn⟩ := cell_num TN L hU hx hw hu; rw [hn]; rfl
    · obtain rfl := grant_unheld TN g1 g2 g3 g4 g5 g6
      simp only [Exec.wv, Exec.acc?, g1]; rfl
    · obtain rfl := cell_free_one h hpc h0 hc hel' g1 g2 g3 g4 ((g6 _).2 ⟨x, hx, y, hy, rfl⟩)
      exact (W.ha.rf_self hrf (not_init_own h)).elim

/-- **The cells of Tensor Memory are safe.** -/
theorem cells_safe (TN : Totals W N) (L : Lent W) (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) (hX : (k.prog d).Executes W.runs W.H) (hc : c < 148) (hx : x < 128) (hy : y < 512) : Safe W (.cell c x y) := by
  have use : ∀ {e : W.E}, ¬W.H.IsInit e → W.H.In e (.cell c x y) → CU W c x y e := fun hi hl => cell_use TN hl hi hx hy
  obtain ⟨hsp, hho⟩ := res_cell W c x y
  -- who writes no number, and who no plain value
  have val : ∀ {e : W.E}, ¬W.H.IsInit e → W.H.In e (.cell c x y) → W.H.Writes e → (∃ n, W.H.wv e = .num n) ∧ (∃ i0 b, W.H.ev e = .unit i0 b) ∨
      W.H.wv e = .leftover ∧ (∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev e = .own t (t, i) j (.acc b) ∧ W.pc t i = 146 ∧ ld t.1 = ld c) ∨
      W.H.wv e = .unheld ∧ ∃ (t : Thread k) (i : Nat) (b : Access Loc Empty .thread), W.H.ev e = .own t (t, i) 2 (.acc b) ∧ W.pc t i = 5399 ∧ t.1.val = c ∧ W.H.allocator e = true := fun {e} hi hl hw => by
    have hU := use hi hl
    rcases unit_or hU with hu | ⟨u, j, v', cs', g1, g2, g3, g4, g5, g6⟩ | ⟨u, j, v', cs', g1, g2, g3, g4, g6⟩
    · exact .inl ⟨cell_num TN L hU hx hw hu, hu⟩
    · obtain rfl := grant_unheld TN g1 g2 g3 g4 g5 g6
      exact .inr (.inl ⟨by simp only [Exec.wv, Exec.acc?, g1]; rfl, _, _, _, _, g1, g2, g5⟩)
    · obtain ⟨n, rfl⟩ := free_num TN L g1 g2 g3 g4 g6
      exact .inr (.inr ⟨by simp only [Exec.wv, Exec.acc?, g1]; rfl, _, _, _, g1, g2, g4, free_alloc g1 rfl⟩)
  have cau : ∀ {a b : W.E}, ¬W.H.IsInit a → ¬W.H.IsInit b → W.H.In a (.cell c x y) → W.H.In b (.cell c x y) → W.H.BaseCause a b → a ≠ b → W.H.Cause a b := fun ha hb hla hlb h hne => h.cause hne (cell_proxy (use ha hla) hla) (cell_proxy (use hb hlb) hlb)
  refine ⟨fun {a b} hne hw hm hi hi' hl hl' hu => ?_, fun {r w} hr hi ho hl hw hlw => ?_, fun hF {e} hi hm hl op hop => ?_, fun {a b} hco hn ho hwo hib hla hlb => ?_, fun _ {e} _ _ _ _ => by rw [hsp]; exact nofun, fun hd {e} hre => ?_, fun _ _ {a} hw hi hl _ => ?_⟩
  · rcases cell_order TN L hx hy (use hi hl) (use hi' hl') hl hl' hw hne hu with h | h | h
    · exact .inr (.inl (cau hi hi' hl hl' h hne))
    · exact .inr (.inr (.inl (cau hi' hi hl' hl h hne.symm)))
    · exact .inr (.inr (.inr h))
  · have hU := use hi hl
    rcases unit_or hU with hu | ⟨u, j, v', cs', g1, -⟩ | ⟨u, j, v', cs', g1, -⟩
    · obtain ⟨z, z1, z2, z3, z4, z5⟩ := cell_src TN hU hl hx hr hu
      have hzi : ¬W.H.IsInit z := by obtain ⟨_, _, z3⟩ := z3; rintro ⟨_, _, h⟩; rw [z3] at h; cases h
      have over : W.H.co w z → (∃ n, W.H.wv w = .num n) ∨ W.H.Cause r w ∨ ∃ x', W.H.Writes x' ∧ W.H.In x' (.cell c x y) ∧ W.H.co w x' ∧ x' ≠ r ∧ W.H.Cause x' r := fun h => .inr (.inr ⟨z, z1, z2, h, z4, cau hzi hi z2 hl z5 z4⟩)
      by_cases hwi : W.H.IsInit w
      · exact over (W.ha.wf.co_init w z hwi z1 ⟨_, hlw, z2⟩ fun h => hzi (h ▸ hwi))
      · rcases val hwi hlw hw with ⟨h, -⟩ | ⟨-, t, i, j, b, g1, g2, g3⟩ | ⟨-, t, i, b, g1, g2, g3, g4⟩
        · exact .inl h
        · have hne : w ≠ z := by rintro rfl; obtain ⟨_, _, h⟩ := z3; rw [g1] at h; cases h
          exact over (W.ha.co_of_cause hw z1 ⟨_, hlw, z2⟩ hne (cau hwi hzi hlw z2 (cell_grant_first TN g1 g2 g3 (use hzi z2) z2 z3) hne))
        · have hne : r ≠ w := by rintro rfl; obtain ⟨_, _, h⟩ := hu; rw [g1] at h; cases h
          exact .inr (.inl (cau hi hwi hl hlw (free_last TN L g1 g2 g4 g3 hU hl hu) hne))
    · simp [Exec.obj, Exec.acc?, g1, Op.mapR, Op.obj, Upd.obj] at ho
    · simp [Exec.obj, Exec.acc?, g1, Op.mapR, Op.obj, Upd.obj] at ho
  · have hU := use hi hl
    rcases unit_or hU with hu | ⟨u, j, v', cs', g1, g2, g3, g4, g5, g6⟩ | ⟨u, j, v', cs', g1, g2, g3, g4, g6⟩
    · have read : ∀ {i0 : W.E} {b : Access Loc W.E .unit} {o : AsyncOperand} {v : Val}, W.H.ev e = .unit i0 b → b.op = .read .weak (.feed o) v → op.2.defined := fun {i0 b o v} h1 h2 => by
        obtain ⟨n, hn⟩ := hF.value W.ha (r := e) (by simp [Exec.Reads, Exec.acc?, h1, h2, Op.reads]) (by simp [Exec.obj, Exec.acc?, h1, h2, Op.obj])
        simp only [Exec.rv, Exec.acc?, h1, Option.bind_some, h2, Op.rv?, Option.getD_some] at hn
        subst hn
        simp only [Exec.acc?, h1, Option.mem_def, Option.some.injEq] at hop
        subst hop; simp only [h2]; rfl
      rcases work_of hU hl hu with ⟨t, i, n, r, kd, i0, v, k1, -⟩ | ⟨t, i, n, r, i0, b0, w, k1, -, -, -, ⟨-, ⟨m, k2⟩ | ⟨v, k2⟩⟩ | ⟨-, v, k2⟩⟩ | ⟨t, i, n, r, i0, q0, w, k1, -⟩
      · exact read k1 rfl
      · simp only [Exec.acc?, k1, Option.mem_def, Option.some.injEq] at hop
        subst hop; simp only [k2]; rfl
      · exact read k1 k2
      · exact read k1 k2
      · simp only [Exec.acc?, k1, Option.mem_def, Option.some.injEq] at hop
        subst hop; rfl
    · obtain rfl := grant_unheld TN g1 g2 g3 g4 g5 g6
      simp [Exec.acc?, g1, Op.mapR] at hop; subst hop; rfl
    · obtain ⟨n, rfl⟩ := free_num TN L g1 g2 g3 g4 g6
      simp [Exec.acc?, g1, Op.mapR] at hop; subst hop; rfl
  · -- nobody writes over an unheld cell without reading it
    have hwb := hwo.1
    rcases unit_or (use hib hlb) with ⟨i0, b0, hb⟩ | ⟨u, j, v', cs', g1, -⟩ | ⟨u, j, v', cs', g1, -⟩
    · have hUb := use hib hlb
      by_cases hia : W.H.IsInit a
      · obtain ⟨t, i, j, y0, k1, k2, k3⟩ : ∃ (t : Thread k) (i j : Nat) (y0 : Ev Loc), W.H.ev i0 = .own t (t, i) j y0 ∧ 242 ≤ W.pc t i ∧ ld t.1 = ld c := by
          rcases work_of hUb hlb ⟨_, _, hb⟩ with ⟨t, i, n, r, kd, i1, v, k1, k2, k3, k4, k5, -⟩ | ⟨t, i, n, r, i1, b1, w, k1, -⟩ | ⟨t, i, n, r, i1, q0, w, k1, -⟩
          · rw [hb] at k1; cases k1
            exact ⟨_, _, _, _, k2, (by decide : ∀ p ∈ tcL, 242 ≤ p) _ k5, by rw [k3]⟩
          · rw [hb] at k1; cases k1
            exact ⟨_, _, _, _, w.issue, (by decide : ∀ p ∈ matLs, 242 ≤ p) _ w.pc, w.pair⟩
          · rw [hb] at k1; cases k1
            exact ⟨_, _, _, _, w.issue, (by decide : ∀ p ∈ matLs, 242 ≤ p) _ w.pc, w.pair⟩
        obtain ⟨g, u, i', v', cs', g1, g2, g3, g4⟩ := cell_granted (c := c) TN k1 k2 k3 hx hy
        have hg := not_init_own g1
        have hgl : W.H.In g (.cell c x y) := by simpa [Exec.In, Exec.fp, g1, Ev.fp] using g4
        have hgw : W.H.Writes g := by simp [Exec.Writes, Exec.acc?, g1, Op.writes, Op.mapR]
        have hne : g ≠ b := by rintro rfl; rw [g1] at hb; cases hb
        exact hn g (W.ha.wf.co_init a g hia hgw ⟨_, hla, hgl⟩ fun h => hg (h ▸ hia)) (W.ha.co_of_cause hgw hwb ⟨_, hgl, hlb⟩ hne (cau hg hib hgl hlb (cell_grant_first TN g1 g2 g3 hUb hlb ⟨_, _, hb⟩) hne))
      · have hwa := (W.ha.wf.co_wf _ _ hco).1
        rcases val hia hla hwa with ⟨⟨n, h⟩, -⟩ | ⟨h, -⟩ | ⟨-, t, i, b1, g1, g2, g3, g4⟩
        · rw [h] at ho; cases ho
        · rw [h] at ho; cases ho
        · have hne : b ≠ a := by rintro rfl; rw [g1] at hb; cases hb
          exact W.ha.co_cycle hco (W.ha.co_of_cause hwb hwa ⟨_, hlb, hla⟩ hne (cau hib hia hlb hla (free_last TN L g1 g2 g4 g3 hUb hlb ⟨_, _, hb⟩) hne))
    · exact hwo.2 (by simp [Exec.Reads, Exec.acc?, g1, Op.reads, Op.mapR])
    · exact hwo.2 (by simp [Exec.Reads, Exec.acc?, g1, Op.reads, Op.mapR])
  · rw [hho]
    have hi := hre.not_init
    have hl := hre.2.1
    have hor : W.H.originCta e ≠ c := hho ▸ hre.2.2.2
    have hU := use hi hl
    -- the matrix unit's work is heard by the lane that frees
    have work : ∀ {t : Thread k} {i n : Nat} {i0 : W.E} {o : AsyncOp}, Work W c x y e i0 t i n o → W.H.InLifetime c e := fun {t i n i0 o} w => by
      obtain ⟨u, i', f, -, v, -, -, u1, u2, f1, -, -⟩ := frees R hX hd hc
      have hpc : W.pc u i' = 5399 := freed_line f1
      obtain ⟨kd, k1, k2⟩ := mat_kind TN (in_runs w.issue) (past_of w.issue) w.pc w.rnd
      obtain ⟨w8, h1⟩ := free_late L (in_runs f1) (past_of f1) hpc k1 k2 (by rw [w.pair, u1])
      obtain ⟨jw, q, fp, sm, cd, v', h2, h3, h4, h5⟩ := free_wait TN (in_runs f1) (past_of f1) hpc h1 w8
      have hF : Fore W u jw := by
        unfold Fore
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have hj := in_runs h5
        have := (W.way u).pot no5406 hj.le ((W.way u).pc_lt hj) (a := 0) (by rw [show (W.st u jw).pc = 2940 from h3]; decide)
        simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
        exact ⟨by omega, by rw [h3]; decide⟩
      exact lives hX hd R hc w.issue ((by decide : ∀ p ∈ matLs, 120 ≤ p) _ w.pc) w.pair.symm (.inr w.of.1) h5 hF (by simp [Exec.tcgen05, h5]) (.inr (prod_told w.issue w.op w.pc w.rnd w.of.1 w.of.2.1 h5 h3 h4 le_rfl rfl (by rw [w.pair, u1])))
    rcases unit_or hU with hu | ⟨u, j, v', cs', g1, g2, g3, g4, g5, g6⟩ | ⟨u, j, v', cs', g1, g2, g3, g4, g6⟩
    · rcases work_of hU hl hu with ⟨t, i, n, r, kd, i0, v, k1, k2, k3, -⟩ | ⟨t, i, n, r, i0, b0, w, -⟩ | ⟨t, i, n, r, i0, q0, w, -⟩
      · exact absurd (by unfold Exec.originCta; rw [k1]; dsimp only; rw [cta_own k2, k3]) hor
      · exact work w
      · exact work w
    · exact own_life R hX hd g1 g2 hc g5.symm
    · exact absurd (by unfold Exec.originCta; rw [g1]; dsimp only; rw [cta_own g1, g4]) hor
  · rcases val hi hl hw with ⟨⟨n, h⟩, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> rfl
end World
end Lachesis.MegaMoe
