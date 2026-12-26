import Kernels.MegaMoeEightGpus.CellsFeed
import Kernels.MegaMoeEightGpus.CellsA

/-! # The cells of Tensor Memory are safe -/

namespace Lachesis.Exec.Admitted

variable {I : Ids} {E : Type} {G : Exec I E} {r : E} {v : Val}

/-- All writes except the initial ones and the read itself follow this read. -/
theorem read_initial (h : G.Admitted)
    (hr : G.Reads r) (hi : ¬G.IsInit r) (hl : ∃ l, G.In r l)
    (hv : v.obj)
    (init : ∀ {y l}, G.IsInit y → G.In y l → G.In r l → G.wv y = v)
    (after : ∀ {y l}, G.Writes y → ¬G.IsInit y → G.In y l → G.In r l → y ≠ r → G.Cause r y) :
    G.rv r = v := by
  have src : ∀ {y l}, G.rf y l r → G.wv y = v := by
    intro y l hrf
    obtain ⟨hy,_,hy',hr'⟩ := h.wf.rf_wf y l r hrf
    by_cases hinit : G.IsInit y
    · exact init hinit hy' hr'
    exact absurd (after hy hinit hy' hr' (by rintro rfl; exact h.rf_self hrf hi)) (h.not_cause_rf hrf)
  obtain ⟨l,hl⟩ := hl
  obtain ⟨w,hw⟩ := h.wf.rf_total r l hr hl
  have ret := h.wf.rv_wf r hr
  obtain ⟨y,_,hy,he⟩ := ret.object_source (ret.obj_of hw (by rw [src hw]; exact hv))
  exact he.symm.trans (src hy)

end Lachesis.Exec.Admitted

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i i' j n n' c x y r r' : Nat} {a b e e' f g i0 w : W.E}

namespace World

/-- A unit's access of a cell goes the common way. -/
theorem cell_proxy (h : CU W c x y e) (hl : W.H.In e (k.own (.cell c x y))) : W.H.proxy e = .generic := by
  have unit : ∀ {i0 : W.E} {b : Access Loc W.E .unit}, W.H.ev e = .unit i0 b → (∀ m, b.op.operand? ≠ some (.map m)) → W.H.proxy e = .generic := fun {i0 b} h1 h2 => by
    have h3 : k.own (.cell c x y) ∈ b.fp := (unit_cell h1).1 hl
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
theorem cell_num (TN : Sums W) (L : Lent W) (h : CU W c x y e) (hx : x < 128) (hw : W.H.Writes e) (hu : ∃ i0 b, W.H.ev e = .unit i0 b) : ∃ n, W.H.wv e = .num n := by
  cases h with
  | grant h => obtain ⟨_, _, h'⟩ := hu; rw [h] at h'; cases h'
  | free h => obtain ⟨_, _, h'⟩ := hu; rw [h] at h'; cases h'
  | load h => simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw
  | prod h _ _ _ _ _ _ _ _ _ _ hop =>
    rcases hop with ⟨m, h1⟩ | ⟨-, v, h1⟩
    · exact ⟨m, by simp [Exec.wv, Exec.acc?, h, h1]⟩
    · simp [Exec.Writes, Exec.acc?, h, h1, Op.writes] at hw
  | scal h _ _ _ _ _ _ _ _ _ _ hop => obtain ⟨v, h1⟩ := hop; simp [Exec.Writes, Exec.acc?, h, h1, Op.writes] at hw
  | copy h h0 _ _ _ hpc => exact scales_num TN L h (by omega) h0 hpc

/-- **Each read of a cell by a unit has a write before it.** -/
theorem cell_src (hx' : k.prog.Executes W.X.all W.H) (TN : Sums W) (NC : Counted W.X) (h : CU W c x y e) (hl : W.H.In e (k.own (.cell c x y))) (hx : x < 128) (hr : W.H.Reads e) (hu : ∃ i0 b, W.H.ev e = .unit i0 b) : ∃ a, W.H.Writes a ∧ W.H.In a (k.own (.cell c x y)) ∧ (∃ i0 b, W.H.ev a = .unit i0 b) ∧ a ≠ e ∧ W.H.BaseCause a e := by
  have r240 : ∀ {r}, r ≤ 192 → r16 r ≤ 192 := fun h => by unfold r16; omega
  have key : ∀ {a : W.E}, W.H.Writes a → ¬W.H.Writes e → a ≠ e := fun h1 h2 h3 => h2 (h3 ▸ h1)
  cases h with
  | grant h => obtain ⟨_, _, h'⟩ := hu; rw [h] at h'; cases h'
  | free h => obtain ⟨_, _, h'⟩ := hu; rw [h] at h'; cases h'
  | load h h0 hc hw hpc hn hP hr' hk hk0 hy =>
    obtain ⟨u, i', a, i1, b, m, -, -, -, -, -, -, h1, h2, h3, h4⟩ := load_src hx' TN NC h h0 hc hw hpc hn hP hy
    have hwa : W.H.Writes a := by simp [Exec.Writes, Exec.acc?, h1, h2, Op.writes]
    exact ⟨a, hwa, (unit_cell h1).2 ((h3 _).2 hy), ⟨_, _, h1⟩, key hwa (by simp [Exec.Writes, Exec.acc?, h, Op.writes]), h4⟩
  | prod h h0 hw hrk hc hpc hn hP hr' hfp hy hop =>
    rcases hop with ⟨m, h1⟩ | ⟨h5, v, h1⟩
    · simp [Exec.Reads, Exec.acc?, h, h1, Op.reads] at hr
    · obtain ⟨i', a, i1, b', m, -, -, -, -, -, h2, h3, h4, h6⟩ := acc_src hx' TN NC ⟨⟨_, h, (hfp _).2 hy, by rw [h1]; rfl⟩, h0, rfl, List.mem_append_left _ hpc, hn, hc⟩ h h1 hpc h5 hP hy
      have hwa : W.H.Writes a := by simp [Exec.Writes, Exec.acc?, h2, h3, Op.writes]
      exact ⟨a, hwa, (unit_cell h2).2 ((h4 _).2 hy), ⟨_, _, h2⟩, key hwa (by simp [Exec.Writes, Exec.acc?, h, h1, Op.writes]), h6⟩
  | @scal t i n r i0 b h h0 hw hrk hc hpc hn hP hr' hy hin hop =>
    obtain ⟨v, h1⟩ := hop
    obtain ⟨i', a, i1, q0, -, -, -, -, -, h2, h3, h4, h5⟩ := scale_src hx' TN NC ⟨⟨_, h, (unit_cell h).1 hl, by rw [h1]; rfl⟩, h0, rfl, List.mem_append_left _ hpc, hn, hc⟩ h h1 hpc hP hin.1 (r240 hr'.2) hx
    have hwa : W.H.Writes a := by simp [Exec.Writes, Exec.acc?, h2, Op.writes]
    exact ⟨a, hwa, (unit_cell h2).2 <| in_cp (by omega) (by omega), ⟨_, _, h2⟩, key hwa (by simp [Exec.Writes, Exec.acc?, h, h1, Op.writes]), h5⟩
  | copy h => simp [Exec.Reads, Exec.acc?, h, Op.reads] at hr

theorem unit_or (h : CU W c x y e) : (∃ i0 b, W.H.ev e = .unit i0 b) ∨ (∃ (t : Thread k) (i : Nat) (v : Val) (cs : List Loc), W.H.ev e = .own t (t, i) 3 (.acc ⟨cs, .rmw .weak (.alloc 0 16) none v⟩) ∧ W.pc t i = 146 ∧ ln t = 0 ∧ rk t = 0 ∧ ld t.1 = ld c ∧ ∀ l, l ∈ cs ↔ CellOf k (ld c) l ∨ CellOf k (ld c + 1) l) ∨
    ∃ (t : Thread k) (i : Nat) (v : Val) (cs : List Loc), W.H.ev e = .own t (t, i) 2 (.acc ⟨cs, .rmw .weak (.dealloc (rk t) 0 16) none v⟩) ∧ W.pc t i = 5771 ∧ ln t = 0 ∧ t.1.val = c ∧ ∀ l, l ∈ cs ↔ CellOf k c l := by
  cases h with
  | grant h hpc h0 hr hc hcs => exact .inr (.inl ⟨_, _, _, _, h, hpc, h0, hr, hc, hcs⟩)
  | free h hpc h0 hc hcs => exact .inr (.inr ⟨_, _, _, _, h, hpc, h0, hc, hcs⟩)
  | load h | prod h | scal h | copy h => exact .inl ⟨_, _, h⟩

theorem cell_init (hl : W.H.In w (k.own (.cell c x y))) (hi : W.H.IsInit w) : W.H.wv w = .unheld := by
  obtain ⟨l', z, hz⟩ := hi
  simp only [Exec.In, Exec.fp, hz, List.mem_singleton] at hl; subst hl
  simp only [Exec.wv, hz, W.he.initial_value hz]
  show ((some k.κ.val).bind (k.S.launches[·]?)).elim _ _ = _
  rw [show (some k.κ.val).bind (k.S.launches[·]?) = some k.g from List.getElem?_eq_getElem k.κ.isLt]; rfl
/-- Who is at a cell names cells only, and so by one address. -/
theorem cell_addr (h : CU W c x y e) (hl : W.H.In e (k.own (.cell c x y))) : W.H.address e = some 0 := by
  have key : ∀ {fp : List Loc}, k.own (.cell c x y) ∈ fp → (∀ l ∈ fp, ∃ c x y, l = k.own (.cell c x y)) → k.S.host.address fp = some 0 := fun {fp} h1 h2 => by
    cases fp with
    | nil => cases h1
    | cons l ls =>
      obtain ⟨_, _, _, rfl⟩ := h2 l (.head _)
      exact Launches.address_own (by intro _ _ h; cases h) _
  unfold Exec.address
  cases h with
  | grant h _ _ _ _ hcs => rw [h]; exact key ((own_cell h).1 hl) fun l hl => by rcases (hcs l).1 hl with ⟨x, -, y, -, e⟩ | ⟨x, -, y, -, e⟩ <;> exact ⟨_, _, _, e⟩
  | free h _ _ _ hcs => rw [h]; exact key ((own_cell h).1 hl) fun l hl => by obtain ⟨x, -, y, -, e⟩ := (hcs l).1 hl; exact ⟨_, _, _, e⟩
  | load h => rw [h]; exact key ((unit_cell h).1 hl) fun l hl => ⟨_, _, _, List.mem_singleton.1 hl⟩
  | prod h _ _ _ _ _ _ _ _ hfp => rw [h]; exact key ((unit_cell h).1 hl) fun l hl => by obtain ⟨x, -, y, -, e⟩ := (hfp l).1 hl; exact ⟨_, _, _, e⟩
  | scal h _ _ _ _ _ _ _ _ _ hin => rw [h]; exact key ((unit_cell h).1 hl) hin.2
  | copy h => rw [h]; exact key ((unit_cell h).1 hl) fun l hl => by obtain ⟨x, -, y, -, e⟩ := mem_cpCells.1 hl; exact ⟨_, _, _, e⟩

/-- **The grant finds the cells held by nobody.** -/
theorem grant_unheld (TN : Sums W) (NC : Counted W.X) {v : Val} {cs : List Loc} (h : W.H.ev e = .own t (t, i) 3 (.acc ⟨cs, .rmw .weak (.alloc 0 16) none v⟩)) (hpc : W.pc t i = 146) (h0 : ln t = 0) (hr : rk t = 0) (hc : ld t.1 = ld c) (hcs : ∀ l, l ∈ cs ↔ CellOf k (ld c) l ∨ CellOf k (ld c + 1) l) : v = .unheld := by
  have hin : ∀ {l}, W.H.In e l → ∃ c' x y, ld c' = ld c ∧ x < 128 ∧ y < 512 ∧ l = k.own (.cell c' x y) := fun {l} hl => by
    have hl : l ∈ cs := by rwa [Exec.In, own_fp h (fun l hl => by rcases (hcs l).1 hl with ⟨x, -, y, -, e⟩ | ⟨x, -, y, -, e⟩ <;> exact ⟨_, _, _, e⟩)] at hl
    rcases (hcs l).1 hl with ⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩
    · exact ⟨_, x, y, by unfold ld; omega, hx, hy, rfl⟩
    · exact ⟨_, x, y, by unfold ld; omega, hx, hy, rfl⟩
  have hv : W.H.rv e = .unheld := W.ha.read_initial (r := e) (by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR]) (not_init_own h) ⟨k.own (.cell (ld c) 0 0), (own_cell h).2 <| (hcs _).2 (.inl ⟨0, by decide, 0, by decide, rfl⟩)⟩ rfl
    (fun {y l} hy hl hl' => by
      obtain ⟨c', x, y', -, -, -, rfl⟩ := hin hl'
      exact cell_init hl hy)
    (fun {y l} hw hy hl hl' hne => by
      obtain ⟨c', x, y', hc', hx, hy', rfl⟩ := hin hl'
      have hU := cell_use TN hl hy hx hy'
      suffices hb : W.H.BaseCause e y from hb.cause hne.symm (proxy_own h (by simp)) (cell_proxy hU hl) ((cell_addr (.grant h hpc h0 hr (hc.trans hc'.symm) (by rw [hc']; exact hcs)) hl').trans (cell_addr hU hl).symm)
      rcases unit_or hU with hu | ⟨u, j, v', cs', g1, g2, g3, g4, g5, -⟩ | ⟨u, j, v', cs', g1, g2, g3, g4, -⟩
      · exact grant_first TN NC h hpc (hc.trans hc'.symm) hU hl hu
      · exact absurd (cells_one h hpc h0 hr g1 g2 g3 g4 (by rw [hc, g5, hc']) ((own_cell h).1 hl') ((own_cell g1).1 hl)).symm hne
      · exact grant_free h hpc g1 g2 (free_alloc g1) (by rw [hc, g4, hc']))
  simpa [Exec.rv, Exec.acc?, h, Op.mapR, Op.rv?] using hv

/-- The grant of a cell, before anything done to it by a unit or the free. -/
theorem cell_granted (TN : Sums W) {y0 : Ev Loc} (he : W.H.ev e = .own t (t, i) j y0) (h2 : 279 ≤ W.pc t i ∧ W.pc t i < 6503) (hc : ld t.1 = ld c) (hx : x < 128) (hy : y < 512) :
    ∃ (g : W.E) (u : Thread k) (i' : Nat) (v : Val) (cs : List Loc), W.H.ev g = .own u (u, i') 3 (.acc ⟨cs, .rmw .weak (.alloc 0 16) none v⟩) ∧ W.pc u i' = 146 ∧ ld u.1 = ld c ∧ k.own (.cell c x y) ∈ cs := by
  obtain ⟨u, i0, -, v2, cs, -, g2, a1, -, -, a3, -, -, a7, a8⟩ := granted he h2
  refine ⟨g2, u, i0, v2, cs, a7, a3, a1.trans hc, (a8 _).2 ?_⟩
  have : c = ld t.1 ∨ c = ld t.1 + 1 := by rw [hc]; unfold ld; omega
  exact this.imp (fun h => ⟨x, hx, y, hy, by rw [← h]⟩) fun h => ⟨x, hx, y, hy, by rw [← h]⟩

/-- **The free finds numbers.** -/
theorem free_finds (TN : Sums W) (NC : Counted W.X) (L : Lent W) {v : Val} {cs : List Loc} (h : W.H.ev e = .own t (t, i) 2 (.acc ⟨cs, .rmw .weak (.dealloc (rk t) 0 16) none v⟩)) (hpc : W.pc t i = 5771) (h0 : ln t = 0) (hc : t.1.val = c) (hcs : ∀ l, l ∈ cs ↔ CellOf k c l) : ∃ n, v = .num n := by
  have hr : W.H.Reads e := by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR]
  have hrv : W.H.rv e = v := by simp [Exec.rv, Exec.acc?, h, Op.mapR, Op.rv?]
  rw [← hrv]
  refine (W.ha.wf.rv_wf e hr).number fun w l hrf => ?_
  obtain ⟨hw, -, hwl, hel⟩ := W.ha.wf.rf_wf _ _ _ hrf
  have hel' : l ∈ cs := by rwa [Exec.In, own_fp h (fun l hl => by obtain ⟨x, -, y, -, e⟩ := (hcs l).1 hl; exact ⟨_, _, _, e⟩)] at hel
  obtain ⟨x, hx, y, hy, rfl⟩ := (hcs l).1 hel'
  by_cases hi : W.H.IsInit w
  · exfalso
    obtain ⟨g, u, i', v', cs', g1, g2, g3, g4⟩ := cell_granted (c := c) TN h (by rw [hpc]; decide) (by rw [hc]) hx hy
    have hne : g ≠ e := by rintro rfl; have := g1.symm.trans h; simp at this
    exact W.ha.no_read_init hrf hi (x := g) (by simp [Exec.Writes, Exec.acc?, g1, Op.writes, Op.mapR]) ((own_cell g1).2 g4) (not_init_own g1) hne ((grant_free g1 g2 h hpc (free_alloc h) (by rw [g3, hc])).cause hne (proxy_own g1 (by simp)) (proxy_own h (by simp)) ((cell_addr (cell_use TN ((own_cell g1).2 g4) (not_init_own g1) hx hy) ((own_cell g1).2 g4)).trans (cell_addr (cell_use TN hel (not_init_own h) hx hy) hel).symm))
  · have hU := cell_use TN hwl hi hx hy
    rcases unit_or hU with hu | ⟨u, j, v', cs', g1, g2, g3, g4, g5, g6⟩ | ⟨u, j, v', cs', g1, g2, g3, g4, g6⟩
    · obtain ⟨n, hn⟩ := cell_num TN L hU hx hw hu; rw [hn]; rfl
    · obtain rfl := grant_unheld TN NC g1 g2 g3 g4 g5 g6
      simp only [Exec.wv, Exec.acc?, g1]; rfl
    · obtain rfl := free_same h hpc h0 hc hel' g1 g2 g3 g4 ((g6 _).2 ⟨x, hx, y, hy, rfl⟩)
      exact (W.ha.rf_self hrf (not_init_own h)).elim

/-- In a run that ended a thread of each block has freed the block's columns, and exited behind that. -/
theorem freed_by (hx : k.prog.Executes W.X.all W.H) (ok : ¬W.H.Failed) (hd : k.prog.Complete W.X.all) (hc : c < 148) : ∃ (u : Thread k) (i m q : Nat) (z : W.E), u.1.val = c ∧ wp u = 8 ∧ W.pc u i = 5771 ∧ i < m ∧ W.H.ev z = .own u (u, m) q .exit := by
  obtain ⟨u, h1, h2, -⟩ := thread W c 8 0 hc (by decide) (by decide)
  obtain ⟨z, m, q, hz, hpc⟩ := W.exits hx ok hd u
  have h7 := potR_at (t := u) (at5771_once _ (by have := rk_lt u; rw [h2]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) (in_runs hz).le (past_of hz) (a := 1) (by rw [hpc]; decide) (by rw [hpc]; decide)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h7
  obtain ⟨i, h8, h9, -⟩ := (W.way u).last_visit (K := 5771) (i := m) (n := cnt (W.st u) 5771 m - 1) (by omega)
  exact ⟨u, i, m, q, z, h1, h2, h9, h8, hz⟩

/-- **The cells of Tensor Memory are safe.** -/
theorem cells_safe (TN : Sums W) (NC : Counted W.X) (L : Lent W) (hX : k.prog.Executes W.X.all W.H) (ok : ¬W.H.Failed) (hc : c < 148) (hx : x < 128) (hy : y < 512) : Safe W (k.own (.cell c x y)) := by
  have use : ∀ {e : W.E}, ¬W.H.IsInit e → W.H.In e (k.own (.cell c x y)) → CU W c x y e := fun hi hl => cell_use TN hl hi hx hy
  obtain ⟨hsp, hho⟩ := res_cell W c x y
  -- who writes no number, and who no plain value
  have val : ∀ {e : W.E}, ¬W.H.IsInit e → W.H.In e (k.own (.cell c x y)) → W.H.Writes e → (∃ n, W.H.wv e = .num n) ∧ (∃ i0 b, W.H.ev e = .unit i0 b) ∨
      W.H.wv e = .leftover ∧ (∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev e = .own t (t, i) j (.acc b) ∧ W.pc t i = 146 ∧ ld t.1 = ld c) ∨
      W.H.wv e = .unheld ∧ ∃ (t : Thread k) (i : Nat) (b : Access Loc Empty .thread), W.H.ev e = .own t (t, i) 2 (.acc b) ∧ W.pc t i = 5771 ∧ t.1.val = c ∧ W.H.allocator e = true := fun {e} hi hl hw => by
    have hU := use hi hl
    rcases unit_or hU with hu | ⟨u, j, v', cs', g1, g2, g3, g4, g5, g6⟩ | ⟨u, j, v', cs', g1, g2, g3, g4, g6⟩
    · exact .inl ⟨cell_num TN L hU hx hw hu, hu⟩
    · obtain rfl := grant_unheld TN NC g1 g2 g3 g4 g5 g6
      exact .inr (.inl ⟨by simp only [Exec.wv, Exec.acc?, g1]; rfl, _, _, _, _, g1, g2, g5⟩)
    · obtain ⟨n, rfl⟩ := free_finds TN NC L g1 g2 g3 g4 g6
      exact .inr (.inr ⟨by simp only [Exec.wv, Exec.acc?, g1]; rfl, _, _, _, g1, g2, g4, free_alloc g1⟩)
  have cau : ∀ {a b : W.E}, ¬W.H.IsInit a → ¬W.H.IsInit b → W.H.In a (k.own (.cell c x y)) → W.H.In b (k.own (.cell c x y)) → W.H.BaseCause a b → a ≠ b → W.H.Cause a b := fun ha hb hla hlb h hne => h.cause hne (cell_proxy (use ha hla) hla) (cell_proxy (use hb hlb) hlb) ((cell_addr (use ha hla) hla).trans (cell_addr (use hb hlb) hlb).symm)
  refine ⟨fun {a b} hne hw hm hi hi' hl hl' hu => ?_, fun {r w} hr hi ho hl hw hlw => ?_, fun hF {e} hi hm hl op hop => ?_, fun {a b} hco hn ho hwo hib hla hlb => ?_, fun _ {e} _ _ _ _ => by rw [hsp]; exact nofun, fun hd {e} hre => ?_, fun _ _ {a} hw hi hl _ => ?_⟩
  · rcases cell_order hX TN NC L hx hy (use hi hl) (use hi' hl') hl hl' hw hne hu with h | h | h
    · exact .inr (.inl (cau hi hi' hl hl' h hne))
    · exact .inr (.inr (.inl (cau hi' hi hl' hl h hne.symm)))
    · exact .inr (.inr (.inr h))
  · have hU := use hi hl
    rcases unit_or hU with hu | ⟨u, j, v', cs', g1, -⟩ | ⟨u, j, v', cs', g1, -⟩
    · obtain ⟨z, z1, z2, z3, z4, z5⟩ := cell_src hX TN NC hU hl hx hr hu
      have hzi : ¬W.H.IsInit z := by obtain ⟨_, _, z3⟩ := z3; rintro ⟨_, _, h⟩; rw [z3] at h; cases h
      have over : W.H.co w z → (∃ n, W.H.wv w = .num n) ∨ W.H.Cause r w ∨ ∃ x', W.H.Writes x' ∧ W.H.In x' (k.own (.cell c x y)) ∧ W.H.co w x' ∧ x' ≠ r ∧ W.H.Cause x' r := fun h => .inr (.inr ⟨z, z1, z2, h, z4, cau hzi hi z2 hl z5 z4⟩)
      by_cases hwi : W.H.IsInit w
      · exact over (W.ha.wf.co_init w z hwi z1 ⟨_, hlw, z2⟩ fun h => hzi (h ▸ hwi))
      · rcases val hwi hlw hw with ⟨h, -⟩ | ⟨-, t, i, j, b, g1, g2, g3⟩ | ⟨-, t, i, b, g1, g2, g3, g4⟩
        · exact .inl h
        · have hne : w ≠ z := by rintro rfl; obtain ⟨_, _, h⟩ := z3; rw [g1] at h; cases h
          exact over (W.ha.co_of_cause hw z1 ⟨_, hlw, z2⟩ hne (cau hwi hzi hlw z2 (grant_first TN NC g1 g2 g3 (use hzi z2) z2 z3) hne))
        · have hne : r ≠ w := by rintro rfl; obtain ⟨_, _, h⟩ := hu; rw [g1] at h; cases h
          exact .inr (.inl (cau hi hwi hl hlw (free_last TN NC L g1 g2 g4 g3 hU hl hu) hne))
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
    · obtain rfl := grant_unheld TN NC g1 g2 g3 g4 g5 g6
      simp [Exec.acc?, g1, Op.mapR] at hop; subst hop; rfl
    · obtain ⟨n, rfl⟩ := free_finds TN NC L g1 g2 g3 g4 g6
      simp [Exec.acc?, g1, Op.mapR] at hop; subst hop; rfl
  · -- nobody writes over an unheld cell without reading it
    have hwb := hwo.1
    rcases unit_or (use hib hlb) with ⟨i0, b0, hb⟩ | ⟨u, j, v', cs', g1, -⟩ | ⟨u, j, v', cs', g1, -⟩
    · have hUb := use hib hlb
      by_cases hia : W.H.IsInit a
      · obtain ⟨t, i, j, y0, k1, k2, k3⟩ : ∃ (t : Thread k) (i j : Nat) (y0 : Ev Loc), W.H.ev i0 = .own t (t, i) j y0 ∧ (279 ≤ W.pc t i ∧ W.pc t i < 6503) ∧ ld t.1 = ld c := by
          rcases work_of hUb hlb ⟨_, _, hb⟩ with ⟨t, i, n, r, kd, i1, v, k1, k2, k3, k4, k5, -⟩ | ⟨t, i, n, r, i1, b1, w, k1, -⟩ | ⟨t, i, n, r, i1, q0, w, k1, -⟩
          · rw [hb] at k1; cases k1
            exact ⟨_, _, _, _, k2, (by decide : ∀ p ∈ tcL, 279 ≤ p ∧ p < 6503) _ k5, by rw [k3]⟩
          · rw [hb] at k1; cases k1
            exact ⟨_, _, _, _, w.issue, (by decide : ∀ p ∈ matLs, 279 ≤ p ∧ p < 6503) _ w.pc, w.pair⟩
          · rw [hb] at k1; cases k1
            exact ⟨_, _, _, _, w.issue, (by decide : ∀ p ∈ matLs, 279 ≤ p ∧ p < 6503) _ w.pc, w.pair⟩
        obtain ⟨g, u, i', v', cs', g1, g2, g3, g4⟩ := cell_granted (c := c) TN k1 k2 k3 hx hy
        have hg := not_init_own g1
        have hgl : W.H.In g (k.own (.cell c x y)) := (own_cell g1).2 g4
        have hgw : W.H.Writes g := by simp [Exec.Writes, Exec.acc?, g1, Op.writes, Op.mapR]
        have hne : g ≠ b := by rintro rfl; rw [g1] at hb; cases hb
        exact hn g (W.ha.wf.co_init a g hia hgw ⟨_, hla, hgl⟩ fun h => hg (h ▸ hia)) (W.ha.co_of_cause hgw hwb ⟨_, hgl, hlb⟩ hne (cau hg hib hgl hlb (grant_first TN NC g1 g2 g3 hUb hlb ⟨_, _, hb⟩) hne))
      · have hwa := (W.ha.wf.co_wf _ _ hco).1
        rcases val hia hla hwa with ⟨⟨n, h⟩, -⟩ | ⟨h, -⟩ | ⟨-, t, i, b1, g1, g2, g3, g4⟩
        · rw [h] at ho; cases ho
        · rw [h] at ho; cases ho
        · have hne : b ≠ a := by rintro rfl; rw [g1] at hb; cases hb
          exact W.ha.co_cycle hco (W.ha.co_of_cause hwb hwa ⟨_, hlb, hla⟩ hne (cau hib hia hlb hla (free_last TN NC L g1 g2 g4 g3 hUb hlb ⟨_, _, hb⟩) hne))
    · exact hwo.2 (by simp [Exec.Reads, Exec.acc?, g1, Op.reads, Op.mapR])
    · exact hwo.2 (by simp [Exec.Reads, Exec.acc?, g1, Op.reads, Op.mapR])
  · rw [hho]
    have hi := hre.not_init
    have hl := hre.2.1
    have hor : W.H.originCta e ≠ (k.κ.val, c) := hho ▸ hre.2.2.2
    have hU := use hi hl
    -- the matrix unit's work is heard by the lane that frees
    have work : ∀ {t : Thread k} {i n : Nat} {i0 : W.E} {o : AsyncOp}, CWork W c x y e i0 t i n o → W.H.InLifetime (k.κ.val, c) e := fun {t i n i0 o} w => by
      obtain ⟨u, i', m, q0, z, u1, u2, hpc, hlt, hz⟩ := freed_by hX ok hd hc
      have hi' : i' < (W.runs u).length := by have := in_runs hz; omega
      have hp' := (past_of hz).mono hlt.le
      obtain ⟨kd, k1, k2⟩ := mat_kind TN (in_runs w.issue) (past_of w.issue) w.pc w.rnd
      obtain ⟨w8, h1⟩ := free_late TN L hi' hp' hpc k1 k2 (by rw [w.pair, u1])
      obtain ⟨jw, q, fp, sm, cd, v', h2, h3, h4, h5⟩ := free_wait TN NC hi' hp' hpc h1 w8
      obtain ⟨o, o1, o2, o3⟩ := born w.issue ((by decide : ∀ p ∈ matLs, 120 ≤ p ∧ p < 6503) _ w.pc) hc w.pair.symm
      exact ⟨⟨o, o1, o2, .inr (o3.tail (.inl (.inr (.inl w.of.1))))⟩, z, ⟨_, _, _, hz⟩, by rw [cta_own hz, u1], .inl ((prod_told TN w.issue w.op w.pc w.rnd w.of.1 w.of.2.1 h5 h3 h4 le_rfl rfl (by rw [w.pair, u1])).path (path h5 hz (.inl (by omega)) (by simp [Exec.tcgen05, h5]) (by simp [Exec.tcgen05, hz])))⟩
    rcases unit_or hU with hu | ⟨u, j, v', cs', g1, g2, g3, g4, g5, g6⟩ | ⟨u, j, v', cs', g1, g2, g3, g4, g6⟩
    · rcases work_of hU hl hu with ⟨t, i, n, r, kd, i0, v, k1, k2, k3, -⟩ | ⟨t, i, n, r, i0, b0, w, -⟩ | ⟨t, i, n, r, i0, q0, w, -⟩
      · exact absurd (by unfold Exec.originCta; rw [k1]; dsimp only; rw [cta_own k2, k3]) hor
      · exact work w
      · exact work w
    · exact opens hX ok hd g1 g2 hc g5.symm
    · exact absurd (by unfold Exec.originCta; rw [g1]; dsimp only; rw [cta_own g1, g4]) hor
  · rcases val hi hl hw with ⟨⟨n, h⟩, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> rfl
end World
end Lachesis.MegaMoeEightGpus
