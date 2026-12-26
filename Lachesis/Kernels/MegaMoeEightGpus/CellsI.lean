import Kernels.MegaMoeEightGpus.CellsN
import Kernels.MegaMoeEightGpus.CellsS

/-! # Any two uses of a cell are in order -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i i' j n n' c x y : Nat} {a b e e' i0 i1 : W.E}

namespace World
theorem res_cell (W : World k C) (c x y : Nat) : W.H.space (k.own (.cell c x y)) = .tmem ∧ W.H.home (k.own (.cell c x y)) = (k.κ.val, c) := by
  obtain ⟨_, _, _, _, _, -, -, -, hh, -⟩ := id W.he
  exact ⟨res_space W rfl, by rw [hh]; rfl⟩
/-- A unit's event is at a cell where its access names it. -/
theorem unit_cell {b : Access Loc W.E .unit} (h : W.H.ev e = .unit i0 b) : W.H.In e (k.own (.cell c x y)) ↔ k.own (.cell c x y) ∈ b.fp := haveI := lone_own k.S (Th := k.Th) (o := some k.κ.val) (l := .cell c x y) nofun; in_unit h
theorem own_cell {b : Access Loc Empty .thread} (h : W.H.ev e = .own t (t, i) j (.acc b)) : W.H.In e (k.own (.cell c x y)) ↔ k.own (.cell c x y) ∈ b.fp := haveI := lone_own k.S (Th := k.Th) (o := some k.κ.val) (l := .cell c x y) nofun; in_own h
/-- What names cells only has just those. -/
theorem cells_fp {b : Access Loc W.E .unit} (h : W.H.ev e = .unit i0 b) (hl : ∀ l ∈ b.fp, ∃ c x y, l = k.own (.cell c x y)) : W.H.fp e = b.fp :=
  fp_unit_lone h fun l h1 => by obtain ⟨c, x, y, rfl⟩ := hl l h1; exact lone_own k.S nofun
theorem own_fp {b : Access Loc Empty .thread} (h : W.H.ev e = .own t (t, i) j (.acc b)) (hl : ∀ l ∈ b.fp, ∃ c x y, l = k.own (.cell c x y)) : W.H.fp e = b.fp :=
  fp_own_lone h fun l h1 => by obtain ⟨c, x, y, rfl⟩ := hl l h1; exact lone_own k.S nofun
/-- The cells of a copy that fills the cell's quarter of the lanes and its column. -/
theorem in_cp {col : Nat} (h1 : col ≤ y) (h2 : y < col + 4) : k.own (.cell c x y) ∈ cpCells k c (x / 32) col :=
  mem_cpCells.2 ⟨x % 32, Nat.mod_lt _ (by decide), y - col, by omega, by rw [show 32 * (x / 32) + x % 32 = x by omega, show col + (y - col) = y by omega]⟩

/-- Work of the matrix unit on cell `(c, x, y)`: of which record, in which round. -/
structure CWork (W : World k C) (c x y : Nat) (e i0 : W.E) (t : Thread k) (i n : Nat) (o : AsyncOp) : Prop where
  ev : ∃ b, W.H.ev e = .unit i0 b ∧ k.own (.cell c x y) ∈ b.fp ∧ b.op.obj = false
  issue : W.H.ev i0 = .own t (t, i) 0 (.issue o)
  op : o.committed = true
  pc : W.pc t i ∈ matLs
  rnd : W.rnd t i = n + 1
  pair : ld t.1 = ld c

theorem CWork.of {o : AsyncOp} (w : CWork W c x y e i0 t i n o) : W.H.issueOf e = some i0 ∧ W.H.obj e = false ∧ W.H.In e (k.own (.cell c x y)) ∧ o.tcgen05 = true := by
  obtain ⟨b, h1, h2, h3⟩ := w.ev
  exact ⟨by simp [Exec.issueOf, h1], by simp [Exec.obj, Exec.acc?, h1, h3], (unit_cell h1).2 h2, by unfold AsyncOp.tcgen05; rw [w.op]; rfl⟩
theorem CWork.edge {o : AsyncOp} (w : CWork W c x y e i0 t i n o) : W.H.BasePath i0 e := IssueEdge.base ⟨w.of.2.1, w.of.1⟩
theorem CWork.mem {o : AsyncOp} (w : CWork W c x y e i0 t i n o) : ∃ l, W.H.In e l ∧ W.H.space l = .tmem := ⟨_, w.of.2.2.1, (res_cell W c x y).1⟩

/-- Two works on one cell are one thread's. -/
theorem CWork.lane {o o' : AsyncOp} {x' y' : Nat} (w : CWork W c x y e i0 t i n o) (w' : CWork W c x' y' e' i1 u j n' o') : t = u :=
  mat_lane (in_runs w.issue) (in_runs w'.issue) (past_of w.issue) (past_of w'.issue) (List.mem_append_left _ w.pc) (List.mem_append_left _ w'.pc) (w.pair.trans w'.pair.symm)

/-- Two events of units of one record are of one unit, where the record's own list says so. -/
theorem unit_same {b b' : Access Loc W.E .unit} {n : Nat} {x x' : Ev Loc} (h : W.H.ev e = .unit i0 b) (h' : W.H.ev e' = .unit i1 b') (h0 : W.H.ev i0 = .own t (t, n) 0 x) (h1 : W.H.ev i1 = .own t (t, n) 0 x') {rc : Rec} (hr : (W.runs t)[n]? = some rc)
    (key : ∀ {u j u' j' : Nat} {a a' : Access Loc Nat .unit}, (rc.unit[u]?).bind (·[j]?) = some a → (rc.unit[u']?).bind (·[j']?) = some a' → a.fp = b.fp → a'.fp = b'.fp → u = u') : i0 = i1 := by
  obtain ⟨name, hi, h2⟩ := W.named
  obtain ⟨t1, n1, u, j, rc1, b0, h3, h4, h5, h6, h7⟩ := Prog.unit_name h2 h
  obtain ⟨t2, n2, u', j', rc2, b0', h3', h4', h5', h6', h7'⟩ := Prog.unit_name h2 h'
  have nm : ∀ {i : W.E} {x : Ev Loc} {t' : k.Th} {m u : Nat}, W.H.ev i = .own t (t, n) 0 x → name i = .own t' m 0 u → t' = t ∧ m = n := fun {i x t' m u} h9 h10 => by
    obtain ⟨a, c, h11, h12, -⟩ := Prog.own_name h2 h9
    rw [h12] at h10; cases h10; cases h11; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := nm h0 h6
  obtain ⟨rfl, rfl⟩ := nm h1 h6'
  obtain rfl := Option.some.inj (hr.symm.trans h4)
  obtain rfl := Option.some.inj (hr.symm.trans h4')
  obtain rfl := key h5 h5' (Access.mk.inj h7).1.symm (Access.mk.inj h7').1.symm
  exact hi (h6.trans h6'.symm)

/-- And in one record they are one unit's. -/
theorem CWork.unit (TN : Sums W) {o o' : AsyncOp} {y' : Nat} (w : CWork W c x y e i0 t i n o) (w' : CWork W c x y' e' i1 t i n' o') : W.H.SameUnit e e' := by
  obtain ⟨b, h1, h2, -⟩ := w.ev
  obtain ⟨b', h1', h2', -⟩ := w'.ev
  obtain ⟨rc, hr⟩ : ∃ rc, (W.runs t)[i]? = some rc := ⟨_, List.getElem?_eq_getElem (in_runs w.issue)⟩
  have hv := valid_of_ev w.issue (by simp) hr
  have hp := past_of w.issue
  have hi : i0 = i1 := by
    refine unit_same h1 h1' w.issue w'.issue hr ?_
    rcases List.mem_append.1 w.pc with hm | hm
    · obtain ⟨-, -, n1, r, U, -, -, -, -, -, rfl, h3⟩ := prod_at TN hr hp hv hm
      have key : ∀ {u j : Nat} {a : Access Loc Nat .unit} {x y : Nat}, ((((List.range 2).map U)[u]?).bind (·[j]?)) = some a → k.own (.cell c x y) ∈ a.fp → c = ld t.1 + u := fun {u j a x y} h4 h5 => by
        obtain ⟨un, h6, h7⟩ := Option.bind_eq_some_iff.1 h4
        have hu : u < 2 := by have := (List.getElem?_eq_some_iff.1 h6).1; simpa using this
        rw [List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.some.injEq] at h6; subst h6
        rcases (h3 u hu).all a (List.mem_of_getElem? h7) with h8 | ⟨A, v, rfl, h8⟩ | ⟨D, v, rfl, h8⟩ | ⟨-, D, v, rfl, h8⟩
        · exact (h8 _ h5 _ _ _ rfl).elim
        · obtain ⟨_, -, h9⟩ := h8 _ h5; have h9 := (Prod.mk.inj h9).2; injection h9
        · obtain ⟨_, -, _, -, h9⟩ := (h8 _).1 h5; have h9 := (Prod.mk.inj h9).2; injection h9
        · obtain ⟨_, -, _, -, h9⟩ := (h8 _).1 h5; have h9 := (Prod.mk.inj h9).2; injection h9
      intro u j u' j' a a' h4 h5 h6 h7
      have := key h4 (h6 ▸ h2); have := key h5 (h7 ▸ h2')
      omega
    · obtain ⟨-, -, n1, r, wd, q, tq, L, f, -, -, -, -, -, -, -, -, -, rfl, h3⟩ := cp_at TN hr hp hv hm
      have key : ∀ {u j : Nat} {a : Access Loc Nat .unit} {y : Nat}, (((List.range 8).map fun j => ([⟨L j, .read .weak (.feed .src) (f j)⟩, ⟨cpCells k (ld t.1 + j / 4) (j % 4) (cpCol (W.pc t i) r), .copy 0⟩] : List (Access Loc Nat .unit)))[u]?).bind (·[j]?) = some a → k.own (.cell c x y) ∈ a.fp → c = ld t.1 + u / 4 ∧ x / 32 = u % 4 := fun {u j a y} h4 h5 => by
        obtain ⟨un, h6, h7⟩ := Option.bind_eq_some_iff.1 h4
        have hu : u < 8 := by have := (List.getElem?_eq_some_iff.1 h6).1; simpa using this
        rw [List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.some.injEq] at h6; subst h6
        have h7 := List.mem_of_getElem? h7
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h7
        rcases h7 with rfl | rfl
        · exact (SrcOf.nc W.set (h3 u hu) _ h5 _ _ _ rfl).elim
        · obtain ⟨_, h8, _, -, h9⟩ := mem_cpCells.1 h5
          have h9 := (Prod.mk.inj h9).2
          injection h9 with h9 h10
          exact ⟨h9, by omega⟩
      intro u j u' j' a a' h4 h5 h6 h7
      have := key h4 (h6 ▸ h2); have := key h5 (h7 ▸ h2')
      omega
  exact ⟨i0, w.of.1, by rw [hi]; exact w'.of.1⟩

/-- Pipelined work is in order. -/
theorem CWork.piped {o o' : AsyncOp} {x' y' : Nat} (w : CWork W c x y e i0 t i n o) (w' : CWork W c x' y' e' i1 t j n' o') (h : i < j) (hp : pipes (o, W.H.operand? e) (o', W.H.operand? e') = true) (ho : o = .tcCp true → W.H.Overlap e e') : W.H.BasePath e e' :=
  Pipe.base ⟨i0, i1, o, o', ⟨w.of.1, by simp [Exec.asyncOp, w.issue]⟩, ⟨w'.of.1, by simp [Exec.asyncOp, w'.issue]⟩, po w.issue w'.issue (.inl h), hp, ho⟩

/-- **A later round of the same accumulator.** -/
theorem CWork.later (TN : Sums W) (NC : Counted W.X) {o o' : AsyncOp} {x' y' : Nat} (w : CWork W c x y e i0 t i n o) (w' : CWork W c x' y' e' i1 t j n' o') (h : n < n') (hs : n % 2 = n' % 2) : W.H.BaseCause e e' :=
  (prod_prod TN NC w.issue w.op w.pc w.rnd w.of.1 w.of.2.1 w.mem w'.issue w'.of.2.2.2 w'.pc w'.rnd h hs).path w'.edge

theorem posted_eq (TN : Sums W) {r r' : Nat} (h : W.Posted t.1 n 5 r) (h' : W.Posted t.1 n 5 r') : r = r' := post_pair TN h h' rfl

/-- What a use of a cell by the matrix unit is, as work. -/
theorem work_of (h : CU W c x y e) (hl : W.H.In e (k.own (.cell c x y))) (hu : ∃ i0 b, W.H.ev e = .unit i0 b) : (∃ (t : Thread k) (i n r kd : Nat) (i0 : W.E) (v : Val), W.H.ev e = .unit i0 ⟨[k.own (.cell c x y)], .read .weak (.feed .tmem) v⟩ ∧ W.H.ev i0 = .own t (t, i) 0 (.issue .tcLd) ∧ t.1.val = c ∧ 8 ≤ wp t ∧ W.pc t i ∈ tcL ∧ W.rnd t i = n + 1 ∧ W.Posted c n 0 kd ∧ kd ≠ 0 ∧ r16 r ≤ 192 ∧ AccOf k c n (r16 r) (k.own (.cell c x y))) ∨
    (∃ (t : Thread k) (i n r : Nat) (i0 : W.E) (b : Access Loc W.E .unit), CWork W c x y e i0 t i n (.mma (192 * (n % 2)) (256, r16 r)) ∧ W.H.ev e = .unit i0 b ∧ W.Posted t.1 n 5 r ∧ W.pc t i ∈ mmaLs ∧ r16 r ≤ 192 ∧ ((AccOf k c n (r16 r) (k.own (.cell c x y)) ∧ ((∃ m, b.op = .write .weak m) ∨ ∃ v, b.op = .read .weak (.feed .acc) v)) ∨ 384 ≤ y ∧ ∃ v, b.op = .read .weak (.feed .tmem) v)) ∨
    ∃ (t : Thread k) (i n r : Nat) (i0 q0 : W.E), CWork W c x y e i0 t i n (.tcCp true) ∧ W.H.ev e = .unit i0 ⟨cpCells k c (x / 32) (cpCol (W.pc t i) r), .copy q0⟩ ∧ W.Posted t.1 n 5 r ∧ W.pc t i ∈ cpLs ∧ r16 r ≤ 192 ∧ cpCol (W.pc t i) r ≤ y ∧ y < cpCol (W.pc t i) r + 4 := by
  have r240 : ∀ {r}, r ≤ 192 → r16 r ≤ 192 := fun h => by unfold r16; omega
  cases h with
  | grant h => obtain ⟨_, _, h'⟩ := hu; rw [h] at h'; cases h'
  | free h => obtain ⟨_, _, h'⟩ := hu; rw [h] at h'; cases h'
  | load h h0 hc hw hpc hn hP hr hk hk0 hy => exact .inl ⟨_, _, _, _, _, _, _, h, h0, hc, hw, hpc, hn, hk, hk0, r240 hr.2, hy⟩
  | prod h h0 hw hrk hc hpc hn hP hr hfp hy hop =>
    refine .inr (.inl ⟨_, _, _, _, _, _, ⟨⟨_, h, (hfp _).2 hy, ?_⟩, h0, rfl, List.mem_append_left _ hpc, hn, hc⟩, h, hP, hpc, r240 hr.2, .inl ⟨hy, hop.imp id fun h => h.2⟩⟩)
    rcases hop with ⟨_, h⟩ | ⟨-, _, h⟩ <;> rw [h] <;> rfl
  | scal h h0 hw hrk hc hpc hn hP hr hy hin hop =>
    refine .inr (.inl ⟨_, _, _, _, _, _, ⟨⟨_, h, (unit_cell h).1 hl, ?_⟩, h0, rfl, List.mem_append_left _ hpc, hn, hc⟩, h, hP, hpc, r240 hr.2, .inr ⟨hy, hop⟩⟩)
    obtain ⟨_, h⟩ := hop; rw [h]; rfl
  | @copy t i n r i0 q0 h h0 hw hrk hc hpc hn hP hr hy =>
    exact .inr (.inr ⟨_, _, _, _, _, _, ⟨⟨_, h, in_cp (by omega) (by omega), rfl⟩, h0, rfl, List.mem_append_right _ hpc, hn, hc⟩, h, hP, hpc, r240 hr.2, hy⟩)

/-- One event frees a block's cells. -/
theorem free_same {b b' : Access Loc Empty .thread} (h : W.H.ev e = .own t (t, i) 2 (.acc b)) (h1 : W.pc t i = 5771) (h2 : ln t = 0) (h3 : t.1.val = c) (h4 : k.own (.cell c x y) ∈ b.fp)
    (h' : W.H.ev e' = .own u (u, i') 2 (.acc b')) (h1' : W.pc u i' = 5771) (h2' : ln u = 0) (h3' : u.1.val = c) (h4' : k.own (.cell c x y) ∈ b'.fp) : e = e' :=
  free_one h h1 h2 h' h1' h2' (h3.trans h3'.symm) (.inr ⟨⟨_, _, _, h4⟩, _, _, _, h4'⟩)

/-- **The grant comes before each other use.** -/
theorem grant_first (TN : Sums W) (NC : Counted W.X) {bg : Access Loc Empty .thread} (hg : W.H.ev a = .own u (u, i') j (.acc bg)) (h1 : W.pc u i' = 146) (hc : ld u.1 = ld c) (h : CU W c x y b) (hl : W.H.In b (k.own (.cell c x y))) (hu : ∃ i0 b0, W.H.ev b = .unit i0 b0) : W.H.BaseCause a b := by
  rcases work_of h hl hu with ⟨t, i, n, r, kd, i0, v, k1, k2, k3, k4, k5, -⟩ | ⟨t, i, n, r, i0, b0, w, -⟩ | ⟨t, i, n, r, i0, q0, w, -⟩
  · exact grant_work TN NC k2 rfl (.inr ⟨k5, k4⟩) hg h1 (by rw [hc, k3]) (by simp [Exec.issueOf, k1]) (by simp [Exec.obj, Exec.acc?, k1, Op.obj])
  · exact grant_work TN NC w.issue w.of.2.2.2 (.inl w.pc) hg h1 (hc.trans w.pair.symm) w.of.1 w.of.2.1
  · exact grant_work TN NC w.issue w.of.2.2.2 (.inl w.pc) hg h1 (hc.trans w.pair.symm) w.of.1 w.of.2.1
/-- **And the free after each.** -/
theorem free_last (TN : Sums W) (NC : Counted W.X) (L : Lent W) {bf : Access Loc Empty .thread} (hf : W.H.ev b = .own u (u, i') 2 (.acc bf)) (h1 : W.pc u i' = 5771) (hal : W.H.allocator b = true) (hc : u.1.val = c) (h : CU W c x y a) (hl : W.H.In a (k.own (.cell c x y))) (hu : ∃ i0 b0, W.H.ev a = .unit i0 b0) : W.H.BaseCause a b := by
  rcases work_of h hl hu with ⟨t, i, n, r, kd, i0, v, k1, k2, k3, k4, k5, k6, k7, k8, -⟩ | ⟨t, i, n, r, i0, b0, w, -⟩ | ⟨t, i, n, r, i0, q0, w, -⟩
  · exact load_free TN NC L k1 k2 k3 k4 k5 k6 k7 k8 hf h1 hal hc
  · exact prod_free TN NC L w.issue w.op w.pc w.rnd w.of.1 w.of.2.1 hf h1 hal (by rw [w.pair, hc])
  · exact prod_free TN NC L w.issue w.op w.pc w.rnd w.of.1 w.of.2.1 hf h1 hal (by rw [w.pair, hc])

/-- **A load and the matrix unit's work on its accumulator**: the work of its round and before comes first, that of later rounds after it. -/
theorem load_work (TN : Sums W) (NC : Counted W.X) {o : AsyncOp} {v : Val} (h : W.H.ev a = .unit i0 ⟨[k.own (.cell c x y)], .read .weak (.feed .tmem) v⟩) (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue .tcLd)) (hc : t.1.val = c) (hw : 8 ≤ wp t) (hpc : W.pc t i ∈ tcL) (hn : W.rnd t i = n + 1) (w : CWork W c x y b i1 u j n' o) (hs : n % 2 = n' % 2) :
    if n' ≤ n then W.H.BaseCause b a else W.H.BaseCause a b := by
  split
  · rename_i hle
    obtain ⟨jw, q, f, fp, sm, cd, v', a1, a2, a3, a4, a5, a6⟩ := load_open TN NC h0 rfl hpc hw
    exact (((prod_told TN w.issue w.op w.pc w.rnd w.of.1 w.of.2.1 a4 a2 (a3.trans hn) hle hs.symm (by rw [w.pair, hc])).path (to_after a4 a5 (by omega) (by simp [Exec.allocator, Exec.tcgen05, a4]))).path a6).path
      (IssueEdge.base ⟨by simp [Exec.obj, Exec.acc?, h, Op.obj], by simp [Exec.issueOf, h]⟩)
  · rename_i hle
    obtain ⟨ia, a0, a1, a2, a3, a4, ⟨z, a5⟩, a6⟩ := load_told (s := t) TN NC w.issue w.of.2.2.2 w.pc w.rnd hw (by rw [w.pair, hc]) (by omega) hs
    obtain ⟨f, b1, b2, b3⟩ := load_out TN NC h h0 hw hpc hn a1 a2 a3 a4
    exact (a6 b1 b2 b3 ⟨_, (unit_cell h).2 (.head _), (res_cell W c x y).1⟩).path w.edge
end World
end Lachesis.MegaMoeEightGpus
