import Kernels.MegaMoe.CellsY

/-! # Who uses a cell of Tensor Memory -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t u : Thread k} {i i' c x y : Nat} {e e' i0 i1 : W.E}

/-- **A use of cell `(c, x, y)`**: the grant and the free; a load of the epilogue; a product's write or its read of what it adds to; its read of scales; and a copy of scales. -/
inductive CU (W : World k d C) (c x y : Nat) (e : W.E) : Prop
  | grant {t : Thread k} {i : Nat} {v : Val} {cs : List Loc} (h : W.H.ev e = .own t (t, i) 3 (.acc ⟨cs, .rmw .weak (.alloc 0 16) none v⟩)) (hpc : W.pc t i = 146) (h0 : ln t = 0) (hr : rk t = 0) (hc : ld t.1 = ld c) (hcs : ∀ l, l ∈ cs ↔ CellOf (ld c) l ∨ CellOf (ld c + 1) l) : CU W c x y e
  | free {t : Thread k} {i : Nat} {v : Val} {cs : List Loc} (h : W.H.ev e = .own t (t, i) 2 (.acc ⟨cs, .rmw .weak (.dealloc (rk t) 0 16) none v⟩)) (hpc : W.pc t i = 5399) (h0 : ln t = 0) (hc : t.1.val = c) (hcs : ∀ l, l ∈ cs ↔ CellOf c l) : CU W c x y e
  | load {t : Thread k} {i n r kd : Nat} {i0 : W.E} {v : Val} (h : W.H.ev e = .unit i0 ⟨[.cell c x y], .read .weak (.feed .tmem) v⟩) (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue .tcLd)) (hc : t.1.val = c) (hw : 8 ≤ wp t) (hpc : W.pc t i ∈ tcL) (hn : W.rnd t i = n + 1) (hP : Posted W c n 5 r)
      (hr : 1 ≤ r ∧ r ≤ 240) (hk : Posted W c n 0 kd) (hk0 : kd ≠ 0) (hy : AccOf c n (r16 r) (.cell c x y)) : CU W c x y e
  | prod {t : Thread k} {i n r : Nat} {i0 : W.E} {b : Access Loc W.E .unit} (h : W.H.ev e = .unit i0 b) (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue (.mma (240 * (n % 2)) (256, r16 r)))) (hw : wp t = 6) (hrk : rk t = 0) (hc : ld t.1 = ld c) (hpc : W.pc t i ∈ mmaLs) (hn : W.rnd t i = n + 1)
      (hP : Posted W t.1 n 5 r) (hr : 1 ≤ r ∧ r ≤ 240) (hfp : ∀ l, l ∈ b.fp ↔ AccOf c n (r16 r) l) (hy : AccOf c n (r16 r) (.cell c x y)) (hop : (∃ m, b.op = .write .weak m) ∨ (W.pc t i = 2177 → W.ρ t i 132002 ≠ 0) ∧ ∃ v, b.op = .read .weak (.feed .acc) v) : CU W c x y e
  | scal {t : Thread k} {i n r : Nat} {i0 : W.E} {b : Access Loc W.E .unit} (h : W.H.ev e = .unit i0 b) (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue (.mma (240 * (n % 2)) (256, r16 r)))) (hw : wp t = 6) (hrk : rk t = 0) (hc : ld t.1 = ld c) (hpc : W.pc t i ∈ mmaLs) (hn : W.rnd t i = n + 1)
      (hP : Posted W t.1 n 5 r) (hr : 1 ≤ r ∧ r ≤ 240) (hy : 480 ≤ y) (hin : ∃ a ∈ scA ++ scB (r16 r), x = a / 2 ^ 16 ∧ y = a % 2 ^ 16) (hop : ∃ v, b.op = .read .weak (.feed .tmem) v) : CU W c x y e
  | copy {t : Thread k} {i n r : Nat} {i0 q0 : W.E} (h : W.H.ev e = .unit i0 ⟨cpCells c (x / 32) (cpCol (W.pc t i) r), .copy q0⟩) (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue (.tcCp true))) (hw : wp t = 6) (hrk : rk t = 0) (hc : ld t.1 = ld c) (hpc : W.pc t i ∈ cpLs) (hn : W.rnd t i = n + 1)
      (hP : Posted W t.1 n 5 r) (hr : 1 ≤ r ∧ r ≤ 240) (hy : cpCol (W.pc t i) r ≤ y ∧ y < cpCol (W.pc t i) r + 4) : CU W c x y e

namespace World
/-- Two units' accesses of one record are of one unit, if their places say so. -/
theorem unit_same {b b' : Access Loc W.E .unit} {n : Nat} {x x' : Ev Loc} (h : W.H.ev e = .unit i0 b) (h' : W.H.ev e' = .unit i1 b') (h0 : W.H.ev i0 = .own t (t, n) 0 x) (h1 : W.H.ev i1 = .own t (t, n) 0 x') {rc : Rec} (hr : (W.runs t)[n]? = some rc)
    (key : ∀ {u j u' j' : Nat} {a a' : Access Loc Nat .unit}, (rc.unit[u]?).bind (·[j]?) = some a → (rc.unit[u']?).bind (·[j']?) = some a' → a.fp = b.fp → a'.fp = b'.fp → u = u') : i0 = i1 := by
  obtain ⟨name, hi, h2⟩ := W.named
  obtain ⟨t1, n1, u, j, rc1, b0, h3, h4, h5, h6, h7⟩ := Prog.unit_name h2 h
  obtain ⟨t2, n2, u', j', rc2, b0', h3', h4', h5', h6', h7'⟩ := Prog.unit_name h2 h'
  have nm : ∀ {i : W.E} {x : Ev Loc} {t' : Thread k} {m u : Nat}, W.H.ev i = .own t (t, n) 0 x → name i = .own t' m 0 u → t' = t ∧ m = n := fun {i x t' m u} h9 h10 => by
    obtain ⟨a, c, h11, h12, -⟩ := Prog.own_name h2 h9
    rw [h12] at h10; cases h10; cases h11; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := nm h0 h6
  obtain ⟨rfl, rfl⟩ := nm h1 h6'
  obtain rfl := Option.some.inj (hr.symm.trans h4)
  obtain rfl := Option.some.inj (hr.symm.trans h4')
  obtain rfl := key h5 h5' (Access.mk.inj h7).1.symm (Access.mk.inj h7').1.symm
  exact hi (h6.trans h6'.symm)

/-- A line that names cells: the allocation, the free, a load, a product or a copy of scales. -/
theorem tm_line {rc : Rec} {b : Access Loc Empty .thread} (hr : (W.runs t)[i]? = some rc) (hp : W.Past t i) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) :
    (∀ un ∈ rc.unit, ∀ b0 ∈ un, ∀ l ∈ b0.fp, NoCell l) ∧ (∀ st ∈ rc.own, ∀ b, Ev.acc b ∈ st → ∀ l ∈ b.fp, NoCell l) ∨ W.pc t i = 146 ∨ W.pc t i = 5399 ∨ (∀ st ∈ rc.own, ∀ b, Ev.acc b ∈ st → ∀ l ∈ b.fp, NoCell l) ∧ (W.pc t i ∈ tcL ∨ W.pc t i ∈ mmaLs ∨ W.pc t i ∈ cpLs) := by
  have N := W.nx hr
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have hf := List.all_eq_true.1 tm_free _ (List.mem_range.2 N.lt)
  have meet : ∀ {b : Access Loc Empty .thread} {c w μ m : Nat}, b.fp = [.meet c w μ m] → ∀ l ∈ b.fp, NoCell l := fun h l hl => by rw [h] at hl; rw [List.mem_singleton.1 hl]; intro _ _ _ h; cases h
  cases h1 : tmFree (line (W.st t i).pc).2 with
  | true =>
    left
    obtain ⟨_, h2, h3⟩ := nc_lies W.set h1 hv
    exact ⟨h2, fun st hst b hb => (h3 st hst b hb).elim (fun h => meet h) id⟩
  | false =>
    right
    rw [h1, Bool.false_or] at hf
    cases h2 : [146, 5399].any (Nat.beq (W.st t i).pc) with
    | true =>
      obtain ⟨q, h3, h4⟩ := List.any_eq_true.1 h2
      rw [Nat.beq_eq] at h4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with h3 | h3
      · exact .inl (h4.trans h3)
      · exact .inr (.inl (h4.trans h3))
    | false =>
      rw [h2, Bool.false_or] at hf
      right; right
      have hall := List.all_eq_true.1 tm_all _ (List.mem_range.2 N.lt)
      have hrest := no_rest hi hp
      have split : takeL.any (fun x => Nat.beq x.1 (W.st t i).pc) = true → ∃ δ, (W.pc t i, δ) ∈ takeL := fun h => by
        obtain ⟨⟨p, δ⟩, h3, h4⟩ := List.any_eq_true.1 h
        rw [Nat.beq_eq] at h4; exact ⟨δ, (show p = W.pc t i from h4) ▸ h3⟩
      split at hf
      · rename_i hln
        rw [hln] at hall
        simp only [Bool.or_eq_true] at hall
        have h5 := split (hall.resolve_right (by rw [show restL = _ from rfl] at *; exact Bool.eq_false_iff.1 hrest))
        have h6 : W.pc t i ∈ mmaLs := by
          obtain ⟨δ, h5⟩ := h5
          have := (by decide +kernel : ∀ x ∈ takeL, x.1 ∈ mmaLs ∨ (match (line x.1).2 with | .mma .. => false | _ => true) = true) _ h5
          exact this.resolve_right (by simp only; rw [show line (W.pc t i) = _ from hln]; simp)
        refine ⟨fun st hst b hb => ?_, .inr (.inl h6)⟩
        obtain ⟨_, _, _, _, _, _, _, _, _, h7⟩ := N.rec_mma hln hv
        rw [h7, List.mem_singleton] at hst; subst hst
        obtain ⟨_, -, h8⟩ := List.mem_map.1 hb; cases h8
      · rename_i hln
        rw [hln] at hall
        simp only [Bool.or_eq_true] at hall
        have h5 := split (hall.resolve_right (by rw [show restL = _ from rfl] at *; exact Bool.eq_false_iff.1 hrest))
        have h6 : W.pc t i ∈ cpLs := by
          obtain ⟨δ, h5⟩ := h5
          have := (by decide +kernel : ∀ x ∈ takeL, x.1 ∈ cpLs ∨ (match (line x.1).2 with | .tcCp .. => false | _ => true) = true) _ h5
          exact this.resolve_right (by simp only; rw [show line (W.pc t i) = _ from hln]; simp)
        refine ⟨fun st hst b hb => ?_, .inr (.inr h6)⟩
        obtain ⟨_, _, _, _, _, _, _, _, h7, -⟩ := N.rec_cp hln hv
        rw [h7, List.mem_singleton] at hst; subst hst
        obtain ⟨_, -, h8⟩ := List.mem_map.1 hb; cases h8
      · rename_i hln
        rw [hln] at hall
        obtain ⟨q, h3, h4⟩ := List.any_eq_true.1 hall
        rw [Nat.beq_eq] at h4
        refine ⟨fun st hst b hb => ?_, .inl ((show q = W.pc t i from h4.symm) ▸ h3)⟩
        obtain ⟨_, _, _, r1, -, -, h7, told, pick, so, ok, h8⟩ := N.rec_tcLd hln hv
        rw [h7] at hst
        rcases List.mem_cons.1 hst with rfl | hst
        · rw [List.mem_singleton] at hb; cases hb
        · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hst
          obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hb
          rcases meet_stages h8 (j := j) (n := m) (by rw [hj]; exact hm) with h9 | ⟨-, h9⟩
          · exact meet h9
          · simp at h9
      · cases hf

/-- The allocation's weak store is to the shared array. -/
theorem alloc_store_nc {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) (hpc : W.pc t i = 146) {st : List (Ev Loc)} (hst : st ∈ rc.own) {fp : List Loc} {m : Nat} (hb : Ev.acc ⟨fp, .write .weak m⟩ ∈ st) : ∀ l ∈ fp, NoCell l := by
  obtain ⟨hl, hn⟩ := at146 hr hpc
  obtain ⟨told, pick, h1⟩ := (W.nx hr).step_of hl hv
  simp only [Instr.step] at h1
  replace h1 := bind_iff.1 h1; obtain ⟨n0, -, h1⟩ := h1
  replace h1 := bind_iff.1 h1; obtain ⟨kk, -, h1⟩ := h1
  replace h1 := bind_iff.1 h1; obtain ⟨la, -, h1⟩ := h1
  replace h1 := bind_iff.1 h1; obtain ⟨x, -, h1⟩ := h1
  replace h1 := bind_iff.1 h1; obtain ⟨ld0, hld, h1⟩ := h1
  replace h1 := bind_iff.1 h1; obtain ⟨ss, -, h1⟩ := h1
  obtain ⟨rs, h2, h1⟩ := tcStep_iff h1
  have hnc := bytes_nc (w := .sp .shared) rfl hld
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hst
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hb
  rcases meet_stages h1 (j := j) (n := q) (by rw [hj]; exact hq) with h3 | ⟨-, h3⟩
  · intro l hl; simp only at h3; rw [h3] at hl; rw [List.mem_singleton.1 hl]; intro _ _ _ h; cases h
  obtain ⟨st', h4, h5⟩ := Option.bind_eq_some_iff.1 h3
  have h4 := List.mem_of_getElem? h4
  have h5 := List.mem_of_getElem? h5
  have last : st' ∈ rs → fp = ld0 := fun h6 => by
    split at h2
    · split at h2
      · obtain rfl := (Option.some.inj h2).symm
        simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at h6
        rcases h6 with ((⟨_, -, rfl⟩ | rfl) | ⟨_, -, rfl⟩) | rfl <;> simp at h5
        exact h5.1
      · replace h2 := bind_iff.1 h2; obtain ⟨_, -, h2⟩ := h2
        replace h2 := bind_iff.1 h2; obtain ⟨cs, -, h2⟩ := h2
        obtain rfl := (Option.some.inj h2).symm
        simp only [List.mem_append] at h6
        rcases h6 with ((((h6 | h6) | h6) | h6) | h6) | h6
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h6; rcases h6 with rfl | rfl <;> simp at h5
        · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h6; simp at h5
        · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h6; simp at h5
        · rw [List.mem_singleton.1 h6] at h5; simp at h5; exact h5.1
        · split at h6
          · cases h6
          · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h6; simp at h5
        · rw [List.mem_singleton.1 h6] at h5; simp at h5
    · obtain rfl := (Option.some.inj h2).symm; cases h6
  rcases List.mem_append.1 h4 with h4 | h4
  · intro l hl; rw [last h4] at hl; exact hnc l hl
  · rw [List.mem_singleton.1 h4] at h5; simp at h5

/-- **Who touches a cell.** -/
theorem cell_use (TN : Totals W N) (hl : W.H.In e (.cell c x y)) (hi : ¬W.H.IsInit e) (hx : x < 128) (hy : y < 512) : CU W c x y e := by
  rcases who hl hi (by intro _ _ _ _ h; cases h) with ⟨t, i, j, b, rc, h, hin⟩ | ⟨i0, t, i, u, b, b0, rc, h, hin⟩
  · obtain ⟨st, hs1, hs2⟩ := h.mem
    have he := h.ev
    have hpc : W.pc t i = 146 ∨ W.pc t i = 5399 := by
      rcases tm_line (b := b) h.rec_ (past_of he) h.val with ⟨-, h1⟩ | h1 | h1 | ⟨h1, -⟩
      · exact (h1 st hs1 b hs2 _ hin _ _ _ rfl).elim
      · exact .inl h1
      · exact .inr h1
      · exact (h1 st hs1 b hs2 _ hin _ _ _ rfl).elim
    obtain ⟨i2, m, rc2, z1, z2, z3⟩ := own_pos he
    cases z1; obtain rfl := Option.some.inj (h.rec_.symm.trans z2)
    obtain ⟨st, z4, z5⟩ := Option.bind_eq_some_iff.1 z3
    have hmeet : ∀ c w μ m, b.fp ≠ [.meet c w μ m] := fun c w μ m h' => by rw [h'] at hin; cases List.mem_singleton.1 hin
    rcases hpc with hpc | hpc
    · obtain ⟨hln, hn⟩ := at146 h.rec_ hpc
      obtain ⟨rest, j', h1, rfl, h2, -⟩ := alloc_ev he hpc hmeet
      have h3 : 2 < rc.own.length := by have := (List.getElem?_eq_some_iff.1 z4).1; omega
      cases h1 with
      | lane v hn =>
        exfalso
        match j', h2 with
        | 0, h2 => simp at h2; subst h2; simp at hin
        | q + 1, h2 => simp at h2
      | odd v0 v1 v2 fp h0 hr hfp =>
        exfalso
        rcases odd_at h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp at hin
        · exact alloc_store_nc h.rec_ h.val hpc hs1 hs2 _ hin _ _ _ rfl
        · simp at hin
        · simp at hin
        · simp at hin
      | even b' v0 v2 v3 v4 v5 fp cs ms h0 hr hfp hcs _ hm =>
        obtain ⟨bb, w0, w2, cs', r2, r4, hb, r5⟩ := alloc_even W.set (W.nx h.rec_) h.val hln hn h0 hr (.inr h3)
        rcases even_at hm h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, v, rfl⟩ | ⟨-, rfl | ⟨-, rfl, -⟩⟩
        · simp at hin
        · obtain ⟨g, hg⟩ := W.back he (.inr ⟨rfl, by decide⟩) ((own_of h.rec_).2 (by rw [r2]; rfl) : ownAt W.runs t i 2 0 = some (.acc (grantA (ld t.1) bb w0)))
          have hb0 : bb = 0 := room_zero hg hb
          have z4 := r4.symm.trans z4
          cases z4
          have z6 := List.mem_singleton.1 (List.mem_of_getElem? z5)
          cases z6
          subst hb0
          have h6 := r5 rfl
          have hc : ld t.1 = ld c := by
            rcases (h6 _).1 hin with ⟨_, -, _, -, h7⟩ | ⟨_, -, _, -, h7⟩ <;> cases h7 <;> unfold ld <;> omega
          exact .grant he hpc h0 hr hc (by rw [← hc]; exact h6)
        · simp at hin
        · simp at hin
        · exact (alloc_store_nc h.rec_ h.val hpc hs1 hs2 _ hin _ _ _ rfl).elim
        · simp at hin
        · simp at hin
        · simp at hin
    · obtain ⟨hln, ha, hn⟩ := at5399 h.rec_ hpc
      obtain ⟨x1, told, pick, ms, v2, rest, ok, h1, hm, h2⟩ := dealloc_rest W.set (W.nx h.rec_) h.val hln ha hn
      rcases meet_stages h1 z3 with h3 | ⟨h3, h4⟩
      · exact absurd h3 (hmeet _ _ _ _)
      obtain ⟨st, h5, h6⟩ := Option.bind_eq_some_iff.1 h4
      have h6 := List.mem_of_getElem? h6
      have wait : st ∈ ms → False := fun h7 => by
        rcases hm with rfl | rfl
        · cases h7
        · rw [List.mem_singleton.1 h7] at h6
          simp only [List.mem_singleton, Ev.acc.injEq] at h6; subst h6; simp at hin
      rcases h2 with ⟨-, rfl⟩ | ⟨h0, v0, v1, cs, hcs, rfl⟩
      · exact (wait (List.mem_of_getElem? h5)).elim
      · cases hj : j - 2 with
        | zero =>
          obtain ⟨w0, w1, cs', r2, r3⟩ := dealloc_cells W.set (W.nx h.rec_) h.val hln ha hn h0 (.inr (by have := (List.getElem?_eq_some_iff.1 z4).1; omega))
          obtain rfl : j = 2 := by omega
          have z4 := r2.symm.trans z4
          cases z4
          have z5 := List.mem_of_getElem? z5
          simp only [List.mem_cons, Ev.acc.injEq, List.not_mem_nil, or_false] at z5
          rcases z5 with rfl | rfl
          · simp at hin
          · have hc : t.1.val = c := by obtain ⟨_, -, _, -, h7⟩ := (r3 _).1 hin; cases h7; rfl
            exact .free he hpc h0 hc (by rw [← hc]; exact r3)
        | succ q => rw [hj] at h5; exact (wait (List.mem_of_getElem? (by simpa using h5))).elim
  · obtain ⟨un, hu1, hu2⟩ := h.mem
    obtain ⟨z, hz1, hz2⟩ := h.issue
    have hi' := h.lt
    have hp : W.Past t i := past_of hz1
    have hpc : W.pc t i ∈ tcL ∨ W.pc t i ∈ mmaLs ∨ W.pc t i ∈ cpLs := by
      rcases tm_line (b := ⟨[], .read .weak .ret (.num 0)⟩) h.rec_ hp h.val with ⟨h1, -⟩ | h1 | h1 | ⟨-, h1⟩
      · exact (h1 un (List.mem_of_getElem? hu1) b0 hu2 _ hin _ _ _ rfl).elim
      · rw [no_unit h.rec_ h.val (.inl h1)] at hu1; simp at hu1
      · rw [no_unit h.rec_ h.val (.inr h1)] at hu1; simp at hu1
      · exact h1
    have hev := h.ev
    have hfp := h.fp
    have hrd := h.read
    have hwr := h.write
    rcases hpc with hpc | hpc | hpc
    · obtain ⟨a1, n, r, r1, ls, f, a2, a3, a4, a5, ⟨kd, a6, a7⟩, e0, a8⟩ := tmLoad_at TN h.rec_ hp h.val hpc
      subst e0
      obtain rfl : u = 0 := by have := (List.getElem?_eq_some_iff.1 hu1).1; simpa using this
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu1; subst hu1
      simp only [List.getElem?_cons_zero, Option.bind_some, Option.some.injEq] at hz2; subst hz2
      obtain ⟨⟨l, j⟩, b1, rfl⟩ := List.mem_map.1 hu2
      obtain rfl : Loc.cell c x y = l := List.mem_singleton.1 hin
      have b2 := a8 _ (List.fst_mem_of_mem_zipIdx b1)
      have b3 : t.1.val = c := by obtain ⟨_, -, _, -, h⟩ := b2; cases h; rfl
      subst b3
      obtain ⟨fp, op⟩ := b
      obtain rfl : fp = _ := hfp
      obtain rfl := (hrd _ _ _).1 rfl
      exact .load hev hz1 rfl a1 hpc a2 a3 ⟨a4, a5⟩ a6 a7 b2
    · obtain ⟨a1, a2, n, r, U, a3, a4, a5, a6, e0, a7⟩ := prod_at TN h.rec_ hp h.val hpc
      subst e0
      have hu : u < 2 := by have := (List.getElem?_eq_some_iff.1 hu1).1; simpa using this
      rw [List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.some.injEq] at hu1; subst hu1
      simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.some.injEq] at hz2; subst hz2
      rcases (a7 u hu).all b0 hu2 with b1 | ⟨A, v, rfl, b1⟩ | ⟨D, v, rfl, b1⟩ | ⟨b2, D, v, rfl, b1⟩
      · exact (b1 _ hin _ _ _ rfl).elim
      · obtain ⟨a, b2, b3⟩ := b1 _ hin
        injection b3 with b3 b4 b5
        exact .scal hev hz1 a1 a2 (by rw [b3]; unfold ld; omega) hpc a3 a4 ⟨a5, a6⟩ (by
          rw [b5]
          rcases List.mem_append.1 b2 with b2 | b2
          · have := (scA_at a b2).2; omega
          · exact (scB_at a (scB_sub (by unfold r16; omega) a b2)).2.1) ⟨a, b2, b4, b5⟩ ⟨v, (hrd _ _ _).1 rfl⟩
      · have b3 := (b1 _).1 hin
        obtain ⟨x', c1, y', c2, c3⟩ := id b3
        injection c3 with c3 c4 c5
        subst c3
        exact .prod hev hz1 a1 a2 (by unfold ld; omega) hpc a3 a4 ⟨a5, a6⟩ (by rw [hfp]; exact b1) b3 (.inl ⟨v, (hwr _ _).1 rfl⟩)
      · have b3 := (b1 _).1 hin
        obtain ⟨x', c1, y', c2, c3⟩ := id b3
        injection c3 with c3 c4 c5
        subst c3
        exact .prod hev hz1 a1 a2 (by unfold ld; omega) hpc a3 a4 ⟨a5, a6⟩ (by rw [hfp]; exact b1) b3 (.inr ⟨b2, v, (hrd _ _ _).1 rfl⟩)
    · obtain ⟨a1, a2, n, r, w, q, tq, L, f, a3, a4, a5, a6, -, -, -, -, e0, a7⟩ := cp_at TN h.rec_ hp h.val hpc
      subst e0
      have hu : u < 8 := by have := (List.getElem?_eq_some_iff.1 hu1).1; simpa using this
      rw [List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.some.injEq] at hu1; subst hu1
      simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.some.injEq] at hz2; subst hz2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu2
      rcases hu2 with rfl | rfl
      · exact (SrcOf.nc W.set (a7 u hu) _ hin _ _ _ rfl).elim
      · obtain ⟨x', c1, y', c2, c3⟩ := mem_cpCells.1 hin
        injection c3 with c3 c4 c5
        obtain ⟨fp, op⟩ := b
        obtain rfl : fp = _ := hfp
        have hrm := h.rmw
        have hws := h.writes
        have hq : u % 4 = x / 32 := by omega
        rw [← c3, hq] at hev
        cases op with
        | copy q0 => exact .copy hev hz1 a1 a2 (by rw [c3]; unfold ld; omega) hpc a3 a4 ⟨a5, a6⟩ (by omega)
        | write s v => cases (hwr s v).2 rfl
        | read s o v => cases (hrd s o v).2 rfl
        | rmw s q w v => cases hrm _ _ _ _ rfl
end World
end Lachesis.MegaMoe
