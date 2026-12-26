import Kernels.MegaMoe.PlacesZ

/-! # The experts' totals, the blocks' counts and the table of rows are safe -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- What each poll of a word makes of a number. -/
theorem spin_acc {t : Thread k} {i j : Nat} {e : W.E} {b : Access Loc Empty .thread} (he : W.H.ev e = .own t (t, i) j (.acc b)) {sm : Strength Rd} {w x y wd n : Nat} {a m : Src Nat} {cm : Cmp} (hl : line (W.pc t i) = (none, .spin sm (.sp .global) w x a [(.setp cm wd false, y, [.reg x, m])] y true))
    (hm : m = .imm n ∨ ∃ r, m = .reg r ∧ r ≠ x ∧ (W.st t i).regs r = some n) {v : Nat} (ha : (W.st t i).val (env k d t) a = some v) (h1 : bufA k ≤ v) (h2 : v + w ≤ bufA k + 371311872) (h3 : v % w = 0) (h4 : 0 < w) :
    ∃ (c : Cond) (u : Val), (b = ⟨gl k v w, .read sm (.test c) u⟩ ∨ b = ⟨gl k v w, .read sm (.wait c) u⟩) ∧ ∀ n, (c.eval (.num n)).isSome := by
  obtain ⟨i', n', rc, h, hr, hs⟩ := own_pos he
  cases h
  have hv := valid_of_ev he (by simp) hr
  have N := W.nx hr
  have hb : (env k d t).bytes (.sp .global) w w v = some (gl k v w) := W.set.glBytes t (buf_room W).1 h1 (by omega) h4 h3
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨v', g1, h⟩ := h
  rw [ha] at g1; cases g1
  replace h := bind_iff.1 h; obtain ⟨l, g2, h⟩ := h
  rw [hb] at g2; cases g2
  replace h := bind_iff.1 h; obtain ⟨c, g3, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  obtain ⟨h5, -⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨st, h6, h7⟩ := Option.bind_eq_some_iff.1 hs
  have h6 := List.mem_of_getElem? h6
  have h7 := List.mem_of_getElem? h7
  rw [← h5] at h6
  have hit : ∀ z, iter (env k d t) (W.st t i) x [(.setp cm wd false, y, [.reg x, m])] z = some (((W.st t i).set x z).set y (AluOp.apply (.setp cm wd false) [z, n])) := fun z => by
    have u1 : ∀ xs, (AluOp.setp cm wd false).unspec xs = none := fun _ => rfl
    rcases hm with rfl | ⟨r, rfl, hr, hn⟩
    · simp only [iter, runBody, List.mapM_cons, List.mapM_nil, TState.val, TState.set, u1, AluOp.arity, guard, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ite_true]; rfl
    · simp only [iter, runBody, List.mapM_cons, List.mapM_nil, TState.val, TState.set, u1, AluOp.arity, guard, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ite_true, hr, ite_false, hn]; rfl
  refine ⟨c, ?_⟩
  have hc : ∀ n, (c.eval (.num n)).isSome := fun z => by
    rw [Cond.loop_iter g3 (by simp) z, hit]; simp [TState.set]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h6
  rcases h6 with rfl | rfl <;> rw [List.mem_singleton] at h7 <;> cases h7
  · exact ⟨_, .inl rfl, hc⟩
  · exact ⟨_, .inr rfl, hc⟩

namespace World
/-- **A use of a word that all use whole**: a zero stored behind the farewell, or a use of one scope that is over by then. -/
def User (W : World k d C) (l : Loc) (s : Nat) (sc : Scope) (e : W.E) : Prop := ∃ (t : Thread k) (i j v : Nat) (op : Op Empty .thread), W.H.ev e = .own t (t, i) j (.acc ⟨gl k v s, op⟩) ∧ bufA k ≤ v ∧ v + s ≤ bufA k + 371311872 ∧ v % s = 0 ∧ (∀ n, W.H.rv e = .num n → ∀ x ∈ W.H.acc? e, x.2.defined = true) ∧
  (op = .write .weak 0 ∧ Aft W t i ∨ op.scope? = some sc ∧ ∀ {z : W.E} {t' : Thread k} {i' j' v' : Nat}, W.H.ev z = .own t' (t', i') j' (.acc ⟨gl k v' s, .write .weak 0⟩) → Aft W t' i' → W.H.In z l → W.H.Cause e z)

/-- **A byte of such a word is safe.** -/
theorem safe_word {l : Loc} {o s : Nat} {sc : Scope} (hs : s = 4 ∨ s = 8) (hsc : sc = .gpu ∨ sc = .sys) (ho : k.allocLoc 1 (bufA k + o) = some l) (h1 : 32 ≤ o) (h2 : o < 155357952) (H : ∀ {e}, W.H.In e l → ¬W.H.IsInit e → W.H.IsMemOp e → User W l s sc e) : Safe W l := by
  have hH : Head k l := ⟨o, by omega, ho⟩
  have hsp : W.H.space l = .global := by
    obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
    obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte ho
    rw [hsp]; rfl
  have num : ∀ {w}, W.H.Writes w → W.H.In w l → ∃ n, W.H.wv w = .num n := fun {w} hw hl => by
    by_cases hi : W.H.IsInit w
    · obtain ⟨l', z, hz⟩ := hi
      obtain rfl : l' = l := by simpa [Exec.In, Exec.fp, hz, eq_comm] using hl
      have this : (k.prog d).init l' = _ := KLaunch.Holds.init W.set.admits (W.set.host.words.2 o (by omega) (by omega)) (j := 0) (l := l') (by decide) (by
        rw [show inBuffer k o + 0 = bufA k + o by unfold inBuffer; rfl]; exact ho)
      rw [← W.he.initial_value hz] at this
      subst this
      exact ⟨_, by simp only [Exec.wv, hz, Exec.acc?]; rfl⟩
    · exact head_num W w hi hw ⟨l, hl, hH⟩
  -- one word
  have one : ∀ {v v' : Nat}, l ∈ gl k v s → l ∈ gl k v' s → v % s = 0 → v' % s = 0 → v = v' := fun {v v'} h3 h4 h5 h6 => by
    obtain ⟨j, h7, h8⟩ := mem_gl h3
    obtain ⟨j', h9, h10⟩ := mem_gl h4
    have := KLaunch.allocLoc_inj h8 h10
    rcases hs with rfl | rfl <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hne hw hm hi hi' hl hl' _
    obtain ⟨t, i, j, v, op, e1, -, -, e2, -, e3⟩ := H hl hi (.inr hw)
    obtain ⟨t', i', j', v', op', f1, -, -, f2, -, f3⟩ := H hl' hi' hm
    obtain rfl := one (by simp only [Exec.In, Exec.fp, e1] at hl; exact hl) (by simp only [Exec.In, Exec.fp, f1] at hl'; exact hl') e2 f2
    rcases e3 with ⟨rfl, e3⟩ | ⟨e3, e4⟩ <;> rcases f3 with ⟨rfl, f3⟩ | ⟨f3, f4⟩
    · refine .inr (.inr (.inr ⟨⟨hw, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩)) <;> simp [Exec.Reads, Exec.Writes, Exec.acc?, Exec.fp, Exec.wv, e1, f1, Op.reads, Op.writes, Op.mapR]
    · exact .inr (.inr (.inl (f4 e1 e3 hl)))
    · exact .inr (.inl (e4 f1 f3 hl'))
    · refine .inl (.inl (.of_acc e1 f1 (.inr ⟨?_, ?_⟩) (by rintro v rfl; cases e3) (by rintro v rfl; cases f3)))
      · rcases hsc with rfl | rfl <;> simp [ScopeIncludes, scope?, acc?, e1, e3]
      · rcases hsc with rfl | rfl <;> simp [ScopeIncludes, scope?, acc?, f1, f3]
  · intro r w _ _ _ _ hw hl
    exact .inl (num hw hl)
  · intro hf e hi hm hl op hop
    obtain ⟨t, i, j, v, op', e1, e2, e3, e4, e5, -⟩ := H hl hi hm
    have hr : ∃ n, W.H.rv e = .num n := by
      by_cases hr : W.H.Reads e
      · refine head_read W hr fun l' hl' => ?_
        obtain ⟨j1, g1, g2⟩ := mem_gl (show l ∈ gl k v s by simp only [Exec.In, Exec.fp, e1] at hl; exact hl)
        obtain ⟨j2, g3, g4⟩ := mem_gl (show l' ∈ gl k v s by simp only [Exec.In, Exec.fp, e1] at hl'; exact hl')
        have := KLaunch.allocLoc_inj g2 ho
        exact ⟨v + j2 - bufA k, by omega, by rw [show bufA k + (v + j2 - bufA k) = v + j2 by omega]; exact g4⟩
      · refine ⟨0, ?_⟩
        cases op' <;> simp [Exec.Reads, Exec.rv, Exec.acc?, e1, Op.reads, Op.rv?, Op.mapR] at hr ⊢
    obtain ⟨n, hn⟩ := hr
    exact e5 n hn op hop
  · intro a b hco _ hob _ _ hl _
    obtain ⟨n, hn⟩ := num (W.ha.wf.co_wf _ _ hco).1 hl
    rw [hn] at hob; cases hob
  · intro _ e _ _ _ _; rw [hsp]; decide
  · intro _ e hr
    rcases hr.2.2.1 with h | h <;> rw [hsp] at h <;> cases h
  · intro _ _ a hw _ hl _
    obtain ⟨n, hn⟩ := num hw hl
    rw [hn]; rfl

/-- A line that stores or updates does nothing else. -/
theorem gwr_writes {t : Thread k} {i : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) (h0 : (line (W.pc t i)).1 = none) (hg : gwr (line (W.pc t i)).2 = true) {st : List (Ev Loc)} (hst : st ∈ rc.own) {b : Access Loc Empty .thread} (hb : Ev.acc b ∈ st) : b.op.writes = true := by
  have N := W.nx hr
  obtain ⟨i', hl⟩ : ∃ i', line (W.pc t i) = (none, i') := ⟨_, Prod.ext h0 rfl⟩
  rw [hl] at hg
  obtain ⟨told, pick, h1⟩ := N.step_of hl hv
  cases i' with
  | st sem sp n a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨v, -, ls, h1, ys, -, rfl, -⟩ := h1
    rw [List.mem_singleton.1 hst] at hb
    obtain ⟨_, -, h6⟩ := List.mem_map.1 hb
    injection h6 with h6; subst h6; rfl
  | atom sem sp n o x a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨v, -, ls, h1, ys, -, _, -, rfl, -⟩ := h1
    rw [List.mem_singleton.1 hst] at hb
    injection List.mem_singleton.1 hb with h3; subst h3; rfl
  | red sem sp n m o a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨v, -, ls, h1, ys, -, _, -, rfl, -⟩ := h1
    rw [List.mem_singleton.1 hst] at hb
    obtain ⟨_, -, h6⟩ := List.mem_map.1 hb
    injection h6 with h6; subst h6; rfl
  | _ => cases hg

theorem zero_form {p : Nat} (hp : p < len) (h : zeroSt p = true) : ∃ w a x, line p = (none, .st .weak (.sp .global) w a [x]) := by
  have ho := List.all_eq_true.1 sizes_ok _ (List.mem_range.2 hp)
  rw [h] at ho
  simp only [Bool.not_true, Bool.false_or] at ho
  unfold sizeOk at ho
  split at ho
  · exact ⟨_, _, _, ‹_›⟩
  · exact ⟨_, _, _, ‹_›⟩
  · cases ho

theorem last_role : ([1020, 1124].all fun p => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.blt w 4) = true := by decide +kernel
theorem last_warp {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = 1020 ∨ W.pc t i = 1124) : wp t < 4 := by
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 last_role (W.pc t i) (by rcases h with h | h <;> rw [h] <;> simp)) (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [role hi hp (by omega)] at h2; simpa [blt_dec] using h2
theorem first_role : ([304, 335].all fun p => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.blt w 4) = true := by decide +kernel
/-- A store of the count or of the table of rows is before the farewell. -/
theorem fore_first {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = 304 ∨ W.pc t i = 335) : Fore W t i := by
  refine fore_d hi hp ?_ (by omega)
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 first_role (W.pc t i) (by rcases h with h | h <;> rw [h] <;> simp)) (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [role hi hp (by omega)] at h2; simpa [blt_dec] using h2

/-- **An add to a block's count is over before anything past the farewell.** -/
theorem adds_over {e1 e2 : W.E} {u t : Thread k} {i1 i2 j1 j2 : Nat} {x : Access Loc Empty .thread} {y2 : Ev Loc} (h1 : W.H.ev e1 = .own u (u, i1) j1 (.acc x)) (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (hpc : W.pc u i1 = 573 ∨ W.pc u i1 = 845) (ht : Aft W t i2) (c2 : W.H.tcgen05 e2 = false) : W.H.BasePath e1 e2 := by
  have TN := told_lanes W
  obtain ⟨R, f, _, A, rfl, -, rc, y, h4, h5⟩ := add_ev TN h1 hpc
  obtain ⟨ua, ia, a, ya, d1, d2, d3, -, d5⟩ := add_over TN h2 ht c2 A.seat
  have hia : ia < (W.runs ua).length := by obtain ⟨_, _, _, e, hr, -⟩ := own_pos d3; cases e; exact (List.getElem?_eq_some_iff.1 hr).1
  obtain ⟨rfl, rfl⟩ := place_once (List.getElem?_eq_some_iff.1 h4).1 hia (past_of h1) (past_of d3) hpc d1 d2.symm
  rwa [own_one h4 h5 h1 d3]

/-- A line's poll of one of these words. -/
theorem poll_user {l : Loc} {s : Nat} {sc : Scope} {t : Thread k} {i j : Nat} {e : W.E} {b : Access Loc Empty .thread} (he : W.H.ev e = .own t (t, i) j (.acc b)) {o0 : Rd} {x y wd n : Nat} {a m : Src Nat} {cm : Cmp} (hl : line (W.pc t i) = (none, .spin (.strong o0 sc) (.sp .global) s x a [(.setp cm wd false, y, [.reg x, m])] y true))
    (hm : m = .imm n ∨ ∃ r, m = .reg r ∧ r ≠ x ∧ (W.st t i).regs r = some n) {v : Nat} (ha : (W.st t i).val (env k d t) a = some v) (h1 : bufA k ≤ v) (h2 : v + s ≤ bufA k + 371311872) (h3 : v % s = 0) (h4 : 0 < s)
    (far : ∀ {z : W.E} {t' : Thread k} {i' j' v' : Nat}, W.H.ev z = .own t' (t', i') j' (.acc ⟨gl k v' s, .write .weak 0⟩) → Aft W t' i' → W.H.In z l → W.H.BasePath e z) : User W l s sc e := by
  obtain ⟨c, u, hb, hc⟩ := spin_acc he hl hm ha h1 h2 h3 h4
  have cause : ∀ {op : Op Empty .thread}, (∀ v, op ≠ .nc v) → W.H.ev e = .own t (t, i) j (.acc ⟨gl k v s, op⟩) → ∀ {z : W.E} {t' : Thread k} {i' j' v' : Nat}, W.H.ev z = .own t' (t', i') j' (.acc ⟨gl k v' s, .write .weak 0⟩) → Aft W t' i' → W.H.In z l → W.H.Cause e z := fun {op} hn he {z t' i' j' v'} hz h5 h6 =>
    W.ha.base_cause (far hz h5 h6) (proxy_own he (by rintro fp v h; injection h with h; injection h with _ h; exact hn _ h)) (write_ordinary hz).2
  have def_ : ∀ {us : Use .thread}, us = .test c ∨ us = .wait c → W.H.ev e = .own t (t, i) j (.acc ⟨gl k v s, .read (.strong o0 sc) us u⟩) → ∀ n, W.H.rv e = .num n → ∀ x ∈ W.H.acc? e, x.2.defined = true := fun {us} hus he n hn x hx => by
    have hu : u = .num n := by simpa [Exec.rv, Exec.acc?, he, Op.rv?, Op.mapR] using hn
    subst hu
    simp only [Exec.acc?, he, Option.mem_def, Option.some.injEq] at hx
    subst hx
    rcases hus with rfl | rfl <;> exact hc n
  rcases hb with rfl | rfl
  · exact ⟨t, i, j, v, _, he, h1, h2, h3, def_ (.inl rfl) he, .inr ⟨rfl, cause (by simp) he⟩⟩
  · exact ⟨t, i, j, v, _, he, h1, h2, h3, def_ (.inr rfl) he, .inr ⟨rfl, cause (by simp) he⟩⟩

/-- The scope in which a word is used. -/
def regionS (o : Nat) : Scope := if o < 37632 then .sys else if o < 37984 then .gpu else .sys

theorem zero_at_line {l : Loc} {o s : Nat} (ho : k.allocLoc 1 (bufA k + o) = some l) (hR : Region o s) {z : W.E} {t : Thread k} {i j v : Nat} (hz : W.H.ev z = .own t (t, i) j (.acc ⟨gl k v s, .write .weak 0⟩)) (hl : W.H.In z l) (h : o < 17280) : W.pc t i = 1124 := by
  have hlow : o < 155357952 := by omega
  obtain ⟨t', i', j', b, rc, g1, g2, g3, g4, ⟨st, g5, g5'⟩, g6⟩ := writer hl (not_init_own hz) (by simp [Exec.Writes, Exec.acc?, hz, Op.writes, Op.mapR]) ho hlow
  rw [hz] at g1
  cases g1
  rcases g6 with g6 | ⟨x, g6, g7, g8, g9⟩ | ⟨-, g6, -⟩
  · have hil := (List.getElem?_eq_some_iff.1 g2).1
    obtain ⟨w, a, x, hln⟩ := zero_form (W.nx g2).lt g6.1
    obtain ⟨y, v', k1, k2, k3⟩ := store_fp W.set (W.nx g2) g3 hln rfl g5 g5'
    obtain rfl : ((a, w * 1) : Src Nat × Nat) = y := List.singleton_inj.1 k1
    obtain ⟨j2, k8, k9⟩ := k3 l (by simp only [Exec.In, Exec.fp, hz] at hl; exact hl)
    exact (zero_word' hil g4 g6.1 hln k2 (by omega) (KLaunch.allocLoc_inj k9 ho) hR).2 h
  · have := (by decide : ∀ x ∈ putL, x.2.2 ≤ 17152 ∨ 17280 ≤ x.2.1 ∨ x.1 = 304) x g6
    have hR' : 17152 ≤ o := by unfold Region at hR; omega
    have := congrArg (·.op) (put304 W hz g2 g3 ⟨st, g5, g5'⟩ (by omega)).2
    simp at this
  · omega

/-- **Who uses one of these words, and how.** -/
theorem users {l : Loc} {o s : Nat} (ho : k.allocLoc 1 (bufA k + o) = some l) (hR : Region o s) {e : W.E} (hl : W.H.In e l) (hi : ¬W.H.IsInit e) (hm : W.H.IsMemOp e) : User W l s (regionS o) e := by
  have TN := told_all_right W
  have hlow : o < 155357952 := by unfold Region at hR; omega
  have hs : s = 4 ∨ s = 8 := by unfold Region at hR; omega
  obtain ⟨-, h64, h16⟩ := buf_room W
  -- a store before the farewell
  have early : ∀ {t : Thread k} {i j v n : Nat} {sc : Scope}, W.H.ev e = .own t (t, i) j (.acc ⟨gl k v s, .write (.strong .relaxed sc) n⟩) → sc = regionS o → bufA k ≤ v → v + s ≤ bufA k + 371311872 → v % s = 0 → i < (W.runs t).length → W.Past t i → (W.pc t i = 304 ∨ W.pc t i = 335) → User W l s (regionS o) e := fun {t i j v n sc} he hsc h1 h2 h3 hi hp hpc =>
    ⟨t, i, j, v, _, he, h1, h2, h3, fun n _ x hx => by simp only [Exec.acc?, he, Option.mem_def, Option.some.injEq] at hx; subst hx; rfl, .inr ⟨by rw [← hsc]; rfl, fun hz h5 _ => by
      obtain ⟨cz, pz⟩ := write_ordinary hz
      obtain ⟨ce, pe⟩ : W.H.tcgen05 e = false ∧ W.H.proxy e = .generic := write_ordinary he
      exact W.ha.base_cause (grid_cross he hz (fore_first hi hp hpc) h5 ce cz) pe pz⟩⟩
  by_cases hw : W.H.Writes e
  · obtain ⟨t, i, j, b, rc, g1, g2, g3, g4, ⟨st, g5, g5'⟩, g6 | ⟨x, g6, g7, g8, g9⟩ | ⟨g6, g7, g8⟩⟩ := writer hl hi hw ho hlow
    · -- a zero
      have hil := (List.getElem?_eq_some_iff.1 g2).1
      have Nx := W.nx g2
      obtain ⟨w, a, x, hln⟩ := zero_form Nx.lt g6.1
      obtain ⟨y, v, k1, k2, k3⟩ := store_fp W.set Nx g3 hln rfl g5 g5'
      obtain rfl : ((a, w * 1) : Src Nat × Nat) = y := List.singleton_inj.1 k1
      obtain ⟨v', y', k4, -, k5, k6, k7⟩ := one_write W g2 g3 hln g5 g5'
      obtain rfl : v = v' := Option.some.inj (k2.symm.trans k4)
      obtain ⟨j2, k8, k9⟩ := k3 l (by simp only [Exec.In, Exec.fp, g1] at hl; exact hl)
      have k9 := KLaunch.allocLoc_inj k9 ho
      obtain ⟨rfl, -⟩ := zero_word' hil g4 g6.1 hln k4 (by omega) k9 hR
      have hroom : bufA k ≤ v ∧ v + w ≤ bufA k + 371311872 := by rcases hs with rfl | rfl <;> omega
      obtain ⟨sm, k10⟩ := zero_write W g2 g3 g6.1 g5 g5'
      have k6 := k6 hroom.1 hroom.2
      rcases b with ⟨fp, op⟩
      simp only at k6 k7 k10
      subst k6
      obtain rfl : op = .write .weak 0 := by rw [k7] at k10 ⊢; injection k10 with _ k10 k11; rw [k11]
      exact ⟨t, i, j, v, _, g1, hroom.1, hroom.2, k5, fun n _ x hx => by simp only [Exec.acc?, g1, Option.mem_def, Option.some.injEq] at hx; subst hx; rfl, .inl ⟨rfl, g6.2⟩⟩
    · have hil := (List.getElem?_eq_some_iff.1 g2).1
      have hy := (by decide : ∀ x ∈ putL, (x.2.2 ≤ 17152 ∨ 17280 ≤ x.2.1 ∨ x.1 = 304) ∧ (x.2.2 ≤ 37632 ∨ 37984 ≤ x.2.1 ∨ x.1 = 573 ∨ x.1 = 845) ∧ (x.2.2 ≤ 21140224 ∨ 22246144 ≤ x.2.1)) x g6
      rcases (show o < 17280 ∧ s = 8 ∧ W.pc t i = 304 ∨ 37632 ≤ o ∧ o < 37984 ∧ s = 4 ∧ (W.pc t i = 573 ∨ W.pc t i = 845) by unfold Region at hR; omega) with ⟨r1, rfl, r3⟩ | ⟨r1, r2, rfl, r3⟩
      · obtain ⟨r4, rfl⟩ := put304 W g1 g2 g3 ⟨st, g5, g5'⟩ r3
        exact early g1 (by unfold regionS; rw [ite_eq_left (by omega)]) (by omega) (by omega) (by omega) hil g4 (.inl r3)
      · obtain ⟨R, f, u, A, -, rfl, -⟩ := add_ev TN.toLanes g1 r3
        have hlow := A.seat.low TN.each (sum_blk TN.small)
        refine ⟨t, i, j, _, _, g1, by omega, by omega, by omega, fun n hn x hx => ?_, .inr ⟨by unfold regionS; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl, fun hz h5 _ => ?_⟩⟩
        · have hu : u = .num n := by simpa [Exec.rv, Exec.acc?, g1, Op.rv?, Op.mapR] using hn
          subst hu
          simp only [Exec.acc?, g1, Option.mem_def, Option.some.injEq] at hx
          subst hx; rfl
        · obtain ⟨cz, pz⟩ := write_ordinary hz
          exact W.ha.base_cause (adds_over g1 hz r3 h5 cz) (proxy_own g1 (by simp)) pz
    · have hil := (List.getElem?_eq_some_iff.1 g2).1
      obtain rfl : s = 4 := by unfold Region at hR; omega
      obtain ⟨v, m, k1, k2, k3, -, k5⟩ := put335 W g1 g2 g3 g4 ⟨st, g5, g5'⟩ g6
      obtain ⟨j2, k6, k7⟩ := k5 l (by simp only [Exec.In, Exec.fp, g1] at hl; exact hl)
      have k7 := KLaunch.allocLoc_inj k7 ho
      have k2 := k2 (by omega) (by omega)
      rcases b with ⟨fp, op⟩
      simp only at k2 k3
      subst k2 k3
      exact early g1 (by unfold regionS; rw [ite_eq_right (by omega), ite_eq_right (by omega)]) (by omega) (by omega) k1 hil g4 (.inr g6)
  · -- a poll
    obtain ⟨t, i, j, b, rc, g1, g2, g3, g4, ⟨st, g5, g5'⟩, g6, g7, y, g8, v, j', g9, g10, g11, g12⟩ := head_use TN hl hi ho hlow
    have hil := (List.getElem?_eq_some_iff.1 g2).1
    have hg : gwr (line (W.pc t i)).2 = false := by
      by_contra hg
      have := gwr_writes g2 g3 g6 (by simpa using hg) g5 g5'
      apply hw
      rcases b with ⟨fp, op⟩
      cases op <;> simp [Exec.Writes, Exec.acc?, g1, Op.writes, Op.mapR] at this ⊢
    have rw_ := read_split TN hil g4 hg g8 g9 g10 g12
    have r1 : 17152 ≤ o ∧ o < 17280 → W.pc t i = 627 ∨ W.pc t i = 1020 := fun h => by simpa using rw_ (17152, 17280, [627, 1020]) (by decide) h.1 h.2
    have r2 : 37632 ≤ o ∧ o < 37984 → W.pc t i = 1437 := fun h => by simpa using rw_ (37632, 37984, [1437]) (by decide) h.1 h.2
    have r3 : 21140224 ≤ o ∧ o < 22246144 → W.pc t i = 663 := fun h => by simpa using rw_ (21140224, 22246144, [663]) (by decide) h.1 h.2
    have hroom : ∀ {a : Src Nat} {s' : Nat}, y = (a, s') → s' = 4 ∨ s' = 8 → bufA k ≤ v ∧ v + s' ≤ bufA k + 371311872 := fun h h' => by
      subst h; simp only at g10 g11
      rcases h' with rfl | rfl <;> omega
    rcases (show o < 17280 ∧ s = 8 ∧ (W.pc t i = 627 ∨ W.pc t i = 1020) ∨ 37632 ≤ o ∧ o < 37984 ∧ s = 4 ∧ W.pc t i = 1437 ∨ 37984 ≤ o ∧ s = 4 ∧ W.pc t i = 663 by unfold Region at hR; omega) with ⟨k1, rfl, k2 | k2⟩ | ⟨k1, k3, rfl, k2⟩ | ⟨k1, rfl, k2⟩
    · rw [show regionS o = .sys by unfold regionS; rw [ite_eq_left (by omega)]]
      have hln : line (W.pc t i) = _ := (congrArg line k2).trans line627
      rw [hln] at g8
      obtain rfl := List.mem_singleton.1 g8
      have hroom := hroom rfl (.inr rfl)
      exact poll_user g1 hln (.inl rfl) g9 hroom.1 hroom.2 g11 (by decide) fun hz h5 _ => polls_over g1 hz (.inl k2) h5 (write_ordinary hz).1
    · rw [show regionS o = .sys by unfold regionS; rw [ite_eq_left (by omega)]]
      have hln : line (W.pc t i) = _ := (congrArg line k2).trans adr1020.1
      rw [hln] at g8
      obtain rfl := List.mem_singleton.1 g8
      have hroom := hroom rfl (.inr rfl)
      refine poll_user g1 hln (.inl rfl) g9 hroom.1 hroom.2 g11 (by decide) fun {z t' i' j2 v'} hz h5 hzl => ?_
      -- its own warp clears the word that it has waited for
      have hz4 := zero_at_line ho hR hz hzl (by omega)
      have hi' : i' < (W.runs t').length := by obtain ⟨_, _, _, e, hr, -⟩ := own_pos hz; cases e; exact (List.getElem?_eq_some_iff.1 hr).1
      have hp' := past_of hz
      have w1 := last_warp hil g4 (.inl k2)
      have w2 := last_warp hi' hp' (.inr hz4)
      obtain ⟨a1, -, a2⟩ := at1020 hil g4 k2
      obtain ⟨b1, -, b2⟩ := at1124 hi' hp' hz4
      rw [g9] at a2
      have a2 := Option.some.inj a2
      -- both words are the one of byte `o`
      have hex : 4 * t.1.val + wp t = 4 * t'.1.val + wp t' := by
        obtain ⟨i1, n, rc', e1, e2, e3⟩ := own_pos hz
        cases e1
        obtain ⟨st', e4, e5⟩ := Option.bind_eq_some_iff.1 e3
        obtain ⟨y, v1, k3, k4, k5⟩ := store_fp W.set (W.nx e2) (valid_of_ev hz (by simp) e2) (g := (line (W.pc t' i')).1) (i := (line (W.pc t' i')).2) rfl (by rw [hz4]; decide +kernel) (List.mem_of_getElem? e4) (List.mem_of_getElem? e5)
        rw [hz4, line1124.1] at k3
        obtain rfl := List.singleton_inj.1 k3
        rw [b2] at k4
        have k4 := Option.some.inj k4
        obtain ⟨j3, k6, k7⟩ := k5 l (by simp only [Exec.In, Exec.fp, hz] at hzl; exact hzl)
        have k7 := KLaunch.allocLoc_inj k7 ho
        simp only at k6
        omega
      have h0 := (W.way t).pot lastT_ok hil.le ((W.way t).pc_lt hil) (a := 0) (by rw [show (W.st t i).pc = 1020 from k2]; decide)
      have h1 := (W.way t').pot lastT_ok hi'.le ((W.way t').pc_lt hi') (a := 1) (by rw [show (W.st t' i').pc = 1124 from hz4]; decide)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h0 h1
      exact mate_cross ⟨Fin.ext (by omega), by omega⟩ line1121.2 line1121.1 g1 hz (spin_ordinary g1 hln) (write_ordinary hz).1 (by omega) (by omega)
    · rw [show regionS o = .gpu by unfold regionS; rw [ite_eq_right (by omega), ite_eq_left (by omega)]]
      have hln : line (W.pc t i) = _ := (congrArg line k2).trans line1437.1
      rw [hln] at g8
      obtain rfl := List.mem_singleton.1 g8
      have hroom := hroom rfl (.inl rfl)
      have Nx := W.nx g2
      have v2 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 1090) (by rw [show (W.st t i).pc = 1437 from k2]; exact line1437.2.1)
      exact poll_user g1 hln (.inr ⟨1090, rfl, by decide, v2⟩) g9 hroom.1 hroom.2 g11 (by decide) fun hz h5 _ => grid_cross g1 hz (la_before hil g4 k2) h5 (spin_ordinary g1 hln) (write_ordinary hz).1
    · rw [show regionS o = .sys by unfold regionS; rw [ite_eq_right (by omega), ite_eq_right (by omega)]]
      have hln : line (W.pc t i) = _ := (congrArg line k2).trans lines_row.2.2.2.2.2
      rw [hln] at g8
      obtain rfl := List.mem_singleton.1 g8
      have hroom := hroom rfl (.inl rfl)
      exact poll_user g1 hln (.inl rfl) g9 hroom.1 hroom.2 g11 (by decide) fun hz h5 _ => polls_over g1 hz (.inr k2) h5 (write_ordinary hz).1

theorem safe_region {o s : Nat} {l : Loc} (ho : k.allocLoc 1 (bufA k + o) = some l) (hR : Region o s) : Safe W l :=
  safe_word (by unfold Region at hR; omega) (by unfold regionS; split <;> [exact .inr rfl; (split <;> [exact .inl rfl; exact .inr rfl])]) ho (by unfold Region at hR; omega) (by unfold Region at hR; omega) (users ho hR)
/-- **The words of the experts' totals are safe.** -/
theorem safe_totals (W : World k d C) : SafeBuf W 17152 17280 := fun _ _ h1 h2 h3 => safe_region h3 (.inl ⟨h1, h2, rfl⟩)
/-- **So are the counts of the blocks' rows.** -/
theorem safe_counts (W : World k d C) : SafeBuf W 37632 37984 := fun _ _ h1 h2 h3 => safe_region h3 (.inr ⟨.inl ⟨h1, h2⟩, rfl⟩)
/-- **And the table of rows.** -/
theorem safe_table (W : World k d C) : SafeBuf W 21140224 22246144 := fun _ _ h1 h2 h3 => safe_region h3 (.inr ⟨.inr ⟨h1, h2⟩, rfl⟩)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.safe_totals
#print axioms Lachesis.MegaMoe.World.safe_counts
#print axioms Lachesis.MegaMoe.World.safe_table
