import Kernels.MegaMoe.PlacesM
import Kernels.MegaMoe.Epi2

/-! # The words by which the products' tasks count their slices, and the launch's last word, are safe

Each is a word that lines of one scope add to or mark, and poll; line 608 and the third clearing set those of the blocks back to 0 behind the farewell, and nobody the last. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- An update of one word of `s` bytes in scope `sc`. -/
def markOk (p s : Nat) (sc : Scope) : Bool := match line p with
  | (none, .red (.strong (.relaxed, _) sc') (.sp .global) s' 1 _ _ [_]) => decide (sc' = sc) && Nat.beq s' s
  | _ => false
/-- A poll of one, against a number that the thread has. -/
def pollOk (p s : Nat) (sc : Scope) : Bool := match line p with
  | (none, .spin (.strong _ sc') (.sp .global) s' x _ [(.setp _ _ false, _, [.reg x', m])] _ true) => decide (sc' = sc) && Nat.beq s' s && Nat.beq x x' && (match m with | .imm _ => true | .reg r => !Nat.beq r x && (rd (bankAt p) (.reg r)).isSome | _ => false) &&
      (match line p with | (_, .spin _ _ _ _ _ [(_, y, _)] y' _) => Nat.beq y y' | _ => false)
  | _ => false

namespace World
/-- What a red of one word records. -/
theorem one_red' (W : World k d C) {t : Thread k} {i : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) {sm : Strength (Rd × Wr)} {o : AtomOp} {s : Nat} {a x : Src Nat} (hl : line (W.pc t i) = (none, .red sm (.sp .global) s 1 o a [x])) {v : Nat} (ha : (W.st t i).val (env k d t) a = some v)
    (g1 : bufA k ≤ v) (g2 : v + s ≤ bufA k + 371311872) (g3 : v % s = 0) (g4 : 0 < s) : ∃ u y, (W.st t i).val (env k d t) x = some y ∧ rc.own = [[.acc ⟨gl k v s, .rmw sm (.atom o [y % 2 ^ (8 * s)] s) none u⟩]] := by
  have N := W.nx hr
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨v', h1, ls, h2, ys, hys, _, -, rfl, -⟩ := h
  rw [ha] at h1; cases h1
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hys
  obtain ⟨y, hx, _, rfl, rfl⟩ := hys
  have h10 := (W.set.gl_get (buf_room W).1 g1 g2).1
  have : ls = [gl k v s] := by
    simp only [Env.elems, List.range_one, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h2
    obtain ⟨_, -, l', h9, _, rfl, rfl⟩ := h2
    simp only [Nat.zero_mul, Nat.add_zero, W.set.global] at h9
    rw [Option.some.inj (h9.symm.trans h10)]
  subst this
  exact ⟨told.own 0, y, hx, by simp [bits]⟩

/-- **A use of byte `o` in a word that lines `Us` update and lines `Ps` poll**: such an update, such a poll, or a zero behind the farewell. -/
structure Use (W : World k d C) (Us Ps : List Nat) (sc : Scope) (s o : Nat) (e : W.E) (t : Thread k) (i j v : Nat) (op : Op Empty .thread) : Prop where
  ev : W.H.ev e = .own t (t, i) j (.acc ⟨gl k v s, op⟩)
  lt : i < (W.runs t).length
  past : W.Past t i
  al : v % s = 0
  at_ : v ≤ bufA k + o ∧ bufA k + o < v + s
  room : bufA k ≤ v ∧ v + s ≤ bufA k + 371311872
  how : op = .write .weak 0 ∧ Aft W t i ∧ zeroSt (W.pc t i) = true ∨
    (W.pc t i ∈ Us ∧ j = 0 ∧ ∃ w a x b u y, line (W.pc t i) = (none, .red (.strong (.relaxed, w) sc) (.sp .global) s 1 a x [b]) ∧ (W.st t i).val (env k d t) x = some v ∧ (W.st t i).val (env k d t) b = some y ∧ op = .rmw (.strong (.relaxed, w) sc) (.atom a [y % 2 ^ (8 * s)] s) none u) ∨
    W.pc t i ∈ Ps ∧ ∃ o0 c u, (op = .read (.strong o0 sc) (.test c) u ∨ op = .read (.strong o0 sc) (.wait c) u) ∧ ∀ n, (c.eval (.num n)).isSome

theorem use_of (TN : Totals W (rowsOf C (rows k))) {lo hi s : Nat} {sc : Scope} {Us Ps : List Nat} (hs : s = 4 ∨ s = 8) (hlo : lo % s = 0 ∧ hi % s = 0 ∧ hi ≤ 155357952) (hP : (lo, hi, Ps) ∈ readT) (hU : ∀ x ∈ putL, x.2.2 ≤ lo ∨ hi ≤ x.2.1 ∨ x.1 ∈ Us) (h335 : hi ≤ 21140224)
    (hu : Us.all (markOk · s sc) = true) (hp' : Ps.all (pollOk · s sc) = true)
    (hz : ∀ {o w : Nat}, lo ≤ o → o < hi → ¬(128 ≤ o ∧ o < 136) → (w = 8 ∧ (∀ r ∈ words4, ¬(r.1 ≤ o ∧ o < r.2)) ∨ w = 4 ∧ ∀ r ∈ words8, ¬(r.1 ≤ o ∧ o < r.2)) → w = s)
    {o : Nat} (h1 : lo ≤ o) (h2 : o < hi) {l : Loc} (ho : k.allocLoc 1 (bufA k + o) = some l) {e : W.E} (hl : W.H.In e l) (hi0 : ¬W.H.IsInit e) : ∃ t i j v op, Use W Us Ps sc s o e t i j v op := by
  obtain ⟨-, h64, h16⟩ := buf_room W
  obtain ⟨t, i, j, b, rc, g1, g2, g3, g4, ⟨st, g5, g5'⟩, g6, g7, y, g8, v, j', g9, g10, g11, g12⟩ := head_use TN hl hi0 ho (by omega)
  have hil := (List.getElem?_eq_some_iff.1 g2).1
  have Nx := W.nx g2
  -- a word on its size that holds byte `o`
  have fits : ∀ {s'}, y.2 = s' → s' = 4 ∨ s' = 8 → (bufA k ≤ v ∧ v + s' ≤ bufA k + 371311872) ∧ v ≤ bufA k + o ∧ bufA k + o < v + s' := fun {s'} h h' => by
    rw [h] at g10 g11
    rcases h' with rfl | rfl <;> omega
  by_cases hg : gwr (line (W.pc t i)).2 = true
  · rcases put_by hil g4 hg g8 g9 g10 g12 (by omega) with ⟨g13, -⟩ | ⟨x, g13, g14, g15, g16⟩ | ⟨-, g13, -⟩
    · -- a zero
      obtain ⟨w, a, x, hln⟩ := zero_form Nx.lt g13
      rw [hln] at g8
      obtain rfl : y = (a, w * 1) := List.mem_singleton.1 g8
      simp only [Nat.mul_one] at g9 g10 g11
      obtain ⟨r1, -, r2⟩ := zero_split hil g4 g13 hln g9 g10 g12
      obtain rfl := hz h1 h2 r1 r2
      obtain ⟨f1, f2⟩ := fits (Nat.mul_one _) hs
      obtain ⟨sm, k10⟩ := zero_write W g2 g3 g13 g5 g5'
      obtain ⟨v', y', k4, -, -, k6, k7⟩ := one_write W g2 g3 hln g5 g5'
      obtain rfl : v = v' := Option.some.inj (g9.symm.trans k4)
      have k6 := k6 f1.1 f1.2
      rcases b with ⟨fp, op⟩
      simp only at k6 k7 k10
      subst k6
      obtain rfl : op = .write .weak 0 := by rw [k7] at k10 ⊢; injection k10 with _ k10 k11; rw [k11]
      refine ⟨t, i, j, v, _, g1, hil, g4, g11, f2, f1, .inl ⟨rfl, ?_, g13⟩⟩
      obtain ⟨t', i', _, _, _, m1, -, -, -, -, m2⟩ := writer hl hi0 (by simp [Exec.Writes, Exec.acc?, g1, Op.writes, Op.mapR]) ho (by omega)
      rw [g1] at m1
      cases m1
      rcases m2 with m2 | ⟨x, m2, m3, -⟩ | ⟨m2, -⟩
      · exact m2.2
      · exfalso
        rw [← m3] at g13
        exact absurd g13 (by rw [(by decide +kernel : ∀ x ∈ putL, zeroSt x.1 = false) x m2]; simp)
      · rw [m2] at g13; exact absurd g13 (by decide +kernel)
    · -- an update
      have hU := (hU x g13).resolve_left (by omega) |>.resolve_left (by omega)
      rw [g14] at hU
      have h3 := List.all_eq_true.1 hu _ hU
      unfold markOk at h3
      split at h3
      swap
      · cases h3
      rename_i w sc' s' a x' b' hln
      rw [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      rw [hln] at g8
      obtain rfl : y = (x', s' * 1) := List.mem_singleton.1 g8
      simp only [Nat.mul_one] at g9 g10 g11
      obtain ⟨f1, f2⟩ := fits (Nat.mul_one _) hs
      obtain ⟨u, y', k1, k2⟩ := one_red' W g2 g3 hln g9 f1.1 f1.2 g11 (by omega)
      obtain ⟨_, n, rc', e1, e2, e3⟩ := own_pos g1
      cases e1
      obtain rfl := Option.some.inj (g2.symm.trans e2)
      rw [k2] at e3
      match j, n, e3 with
      | 0, 0, e3 =>
        have e3 : (⟨gl k v s', .rmw (.strong (.relaxed, w) sc') (.atom a [y' % 2 ^ (8 * s')] s') none u⟩ : Access Loc Empty .thread) = b := by simpa using e3
        subst e3
        exact ⟨t, i, 0, v, _, g1, hil, g4, g11, f2, f1, .inr (.inl ⟨hU, rfl, _, _, _, _, u, _, hln, g9, k1, rfl⟩)⟩
      | 0, n + 1, e3 => simp at e3
      | j + 1, n, e3 => simp at e3
    · omega
  · -- a poll
    have hg : gwr (line (W.pc t i)).2 = false := by simpa using hg
    have hr := read_split TN hil g4 hg g8 g9 g10 g12 _ hP h1 h2
    have h3 := List.all_eq_true.1 hp' _ hr
    unfold pollOk at h3
    split at h3
    swap
    · cases h3
    rename_i o0 sc' s' x a cm wd y0 x' m y1 hln
    rw [hln] at h3
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h3
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hm⟩, rfl⟩ := h3
    rw [hln] at g8
    obtain rfl : y = (a, s') := List.mem_singleton.1 g8
    obtain ⟨f1, f2⟩ := fits rfl hs
    obtain ⟨n, hm⟩ : ∃ n, m = .imm n ∨ ∃ r, m = .reg r ∧ r ≠ x ∧ (W.st t i).regs r = some n := by
      cases m with
      | imm n => exact ⟨n, .inl rfl⟩
      | reg r =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
        obtain ⟨tm, h5⟩ := Option.isSome_iff_exists.1 hm.2
        exact ⟨_, .inr ⟨r, rfl, (fun h => by rw [h, Nat.beq_refl] at hm; cases hm.1 : r ≠ x), rd_ok Nx.win Nx.lt32 Nx.on.2 h5⟩⟩
      | _ => cases hm
    obtain ⟨c, u, hb, hc⟩ := spin_acc g1 hln hm g9 f1.1 f1.2 g11 (by omega)
    rcases hb with rfl | rfl
    · exact ⟨t, i, j, v, _, g1, hil, g4, g11, f2, f1, .inr (.inr ⟨hr, o0, c, u, .inl rfl, hc⟩)⟩
    · exact ⟨t, i, j, v, _, g1, hil, g4, g11, f2, f1, .inr (.inr ⟨hr, o0, c, u, .inr rfl, hc⟩)⟩

/-- Such a use, for `safe_word`: updates and polls are before the farewell, or nothing is cleared. -/
theorem Use.user {Us Ps : List Nat} {sc : Scope} {s o : Nat} {l : Loc} {e : W.E} {t : Thread k} {i j v : Nat} {op : Op Empty .thread} (U : Use W Us Ps sc s o e t i j v op)
    (far : W.pc t i ∈ Us ++ Ps → Fore W t i ∨ ∀ {z : W.E} {t' : Thread k} {i' j' v' : Nat}, W.H.ev z = .own t' (t', i') j' (.acc ⟨gl k v' s, .write .weak 0⟩) → ¬W.H.In z l) : User W l s sc e := by
  refine ⟨t, i, j, v, op, U.ev, U.room.1, U.room.2, U.al, ?_, ?_⟩
  · intro n hn x hx
    have he := U.ev
    simp only [Exec.acc?, he, Option.mem_def, Option.some.injEq] at hx
    subst hx
    rcases U.how with ⟨rfl, -⟩ | ⟨-, -, w, a, x, b, u, y, -, -, -, rfl⟩ | ⟨-, o0, c, u, rfl | rfl, hc⟩
    · rfl
    · obtain rfl : u = .num n := by simpa [Exec.rv, Exec.acc?, he, Op.rv?, Op.mapR] using hn
      rfl
    · obtain rfl : u = .num n := by simpa [Exec.rv, Exec.acc?, he, Op.rv?, Op.mapR] using hn
      exact hc n
    · obtain rfl : u = .num n := by simpa [Exec.rv, Exec.acc?, he, Op.rv?, Op.mapR] using hn
      exact hc n
  · have ord : W.pc t i ∈ Us ++ Ps → W.H.tcgen05 e = false → W.H.proxy e = .generic → ∀ {z : W.E} {t' : Thread k} {i' j' v' : Nat}, W.H.ev z = .own t' (t', i') j' (.acc ⟨gl k v' s, .write .weak 0⟩) → Aft W t' i' → W.H.In z l → W.H.Cause e z := fun h ce pe {z t' i' j' v'} hz h5 h6 => by
      rcases far h with h7 | h7
      · obtain ⟨cz, pz⟩ := write_ordinary hz
        exact W.ha.base_cause (grid_cross U.ev hz h7 h5 ce cz) pe pz
      · exact absurd h6 (h7 hz)
    have he := U.ev
    rcases U.how with ⟨h, h', -⟩ | ⟨h, -, w, a, x, b, u, y, -, -, -, rfl⟩ | ⟨h, o0, c, u, rfl | rfl, hc⟩
    · exact .inl ⟨h, h'⟩
    · exact .inr ⟨rfl, ord (List.mem_append_left _ h) (by simp [Exec.tcgen05, he]) (proxy_own he (by simp))⟩
    · exact .inr ⟨rfl, ord (List.mem_append_right _ h) (by simp [Exec.tcgen05, he]) (proxy_own he (by simp))⟩
    · exact .inr ⟨rfl, ord (List.mem_append_right _ h) (by simp [Exec.tcgen05, he]) (proxy_own he (by simp))⟩

/-! ## What stands before the farewell -/

theorem epi_fore : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 5407, 0)]) [(5406, 1)] q = true := tab_ok (by decide +kernel)
theorem epi_role : ((List.range' 2739 2667).all fun p => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.ble 8 w) = true := by decide +kernel
theorem epi_warp {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 2739 ≤ W.pc t i ∧ W.pc t i < 5406) : 8 ≤ wp t := by
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 epi_role (W.pc t i) (List.mem_range'_1.2 (by omega))) (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [role hi hp (by omega)] at h2; simpa [ble_dec] using h2
/-- A lane of the epilogue among the tasks is before the farewell. -/
theorem fore_epi {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 2739 ≤ W.pc t i ∧ W.pc t i < 5406) : Fore W t i := by
  have h8 := epi_warp hi hp h
  have := (W.way t).pot epi_fore hi.le ((W.way t).pc_lt hi) (a := 0) (by
    change tab _ (W.pc t i) = _
    simp only [tab, ble_dec, blt_dec, show ¬W.pc t i < 248 by omega, show ¬W.pc t i < 1177 by omega, show ¬W.pc t i < 1189 by omega, show ¬W.pc t i < 2738 by omega, show 2739 ≤ W.pc t i by omega, show W.pc t i < 5407 by omega, decide_true, decide_false, Bool.and_false, Bool.and_true, Bool.cond_false, Bool.cond_true])
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  unfold Fore
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact ⟨by omega, by omega⟩

/-- So is the tokens loader among them. -/
theorem fore_la {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 1375 ≤ W.pc t i ∧ W.pc t i < 1545) : Fore W t i := by
  have hw := la_warp hi hp h
  have := (W.way t).pot la_fore hi.le ((W.way t).pc_lt hi) (a := 0) (by
    change tab _ (W.pc t i) = _
    simp only [tab, ble_dec, blt_dec, show ¬W.pc t i < 248 by omega, show ¬W.pc t i < 1174 by omega, show 1367 ≤ W.pc t i by omega, show W.pc t i < 1555 by omega, decide_true, decide_false, Bool.and_false, Bool.and_true, Bool.cond_false, Bool.cond_true])
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  unfold Fore
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  refine ⟨?_, fun h => ?_⟩
  · change cntL [1919, 2346, 2729, 5403, 5922] _ _ = 0
    rw [Epi.cntL_cons (by decide), Epi.cntL_cons (by decide), Epi.cntL_cons (by decide), Epi.cntL_cons (by decide), Epi.cntL_cons (by decide), Epi.cntL_nil]; omega
  · simp only [barLs, List.mem_cons, List.not_mem_nil, or_false] at h; omega

/-- The five words, with the lines that update them and those that poll them, their scope and their size. -/
theorem safe_five (W : World k d C) {lo hi s : Nat} {sc : Scope} {Us Ps : List Nat} (h : (lo, hi, s, sc, Us, Ps) ∈ [(128, 136, 8, Scope.sys, [2753, 5426], [5473]), (4231936, 4232288, 4, .gpu, [4921], []), (8426240, 8426944, 8, .gpu, [4918], [1483]), (16814848, 16815200, 4, .gpu, [4938], [2965]), (21009152, 21013472, 4, .gpu, [], [1443])]) : SafeBuf W lo hi := by
  have TN := told_all_right W
  intro o l h1 h2 ho
  have hs : (s = 4 ∨ s = 8) ∧ (sc = .gpu ∨ sc = .sys) ∧ (lo % s = 0 ∧ hi % s = 0 ∧ hi ≤ 155357952) ∧ (lo, hi, Ps) ∈ readT ∧ (∀ x ∈ putL, x.2.2 ≤ lo ∨ hi ≤ x.2.1 ∨ x.1 ∈ Us) ∧ hi ≤ 21140224 ∧ Us.all (markOk · s sc) = true ∧ Ps.all (pollOk · s sc) = true ∧ 32 ≤ lo ∧ (lo = 128 ∧ hi = 136 ∨ ∀ p ∈ Us ++ Ps, 2739 ≤ p ∧ p < 5406 ∨ 1375 ≤ p ∧ p < 1545) := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> decide +kernel
  have hz : ∀ {o w : Nat}, lo ≤ o → o < hi → ¬(128 ≤ o ∧ o < 136) → (w = 8 ∧ (∀ r ∈ words4, ¬(r.1 ≤ o ∧ o < r.2)) ∨ w = 4 ∧ ∀ r ∈ words8, ¬(r.1 ≤ o ∧ o < r.2)) → w = s := fun {o w} h1 h2 h3 h4 => by
    simp only [words4, words8, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h4
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    omega
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := hs
  refine safe_word s1 s2 ho (by omega) (by omega) fun {e} hl hi0 _ => ?_
  obtain ⟨t, i, j, v, op, U⟩ := use_of TN s1 s3 s4 s5 s6 s7 s8 hz h1 h2 ho hl hi0
  refine U.user fun hpc => ?_
  rcases s10 with ⟨rfl, rfl⟩ | s10
  · -- nobody clears the last word
    refine .inr fun {z t' i' j' v'} hz' hzl => ?_
    obtain ⟨t2, i2, j2, v2, op2, U2⟩ := use_of TN s1 s3 s4 s5 s6 s7 s8 hz h1 h2 ho hzl (not_init_own hz')
    have h3 := U2.ev
    rw [hz'] at h3
    obtain ⟨rfl, e5, -, e6⟩ := Event.own.inj h3
    obtain ⟨-, rfl⟩ := Prod.mk.inj e5
    injection e6 with e6
    have e7 : Op.write .weak 0 = op2 := congrArg (·.op) e6
    subst e7
    rcases U2.how with ⟨-, -, h4⟩ | ⟨-, -, _, _, _, _, _, _, -, -, -, h4⟩ | ⟨-, _, _, _, h4 | h4, -⟩
    · obtain ⟨w, a, x, hln⟩ := zero_form ((W.way t').pc_lt U2.lt) h4
      obtain ⟨_, _, rc, e1, e2, e3⟩ := own_pos hz'
      cases e1
      obtain ⟨st', e4, e5⟩ := Option.bind_eq_some_iff.1 e3
      obtain ⟨v3, y3, k4, -, k5, k6, k7⟩ := one_write W e2 (valid_of_ev hz' (by simp) e2) hln (List.mem_of_getElem? e4) (List.mem_of_getElem? e5)
      obtain ⟨y4, v4, m1, m2, m3⟩ := store_fp W.set (W.nx e2) (valid_of_ev hz' (by simp) e2) hln rfl (List.mem_of_getElem? e4) (List.mem_of_getElem? e5)
      obtain rfl : ((a, w * 1) : Src Nat × Nat) = y4 := List.singleton_inj.1 m1
      obtain ⟨j3, m4, m5⟩ := m3 l (by simp only [Exec.In, Exec.fp, hz'] at hzl; exact hzl)
      exact (zero_split U2.lt U2.past h4 hln m2 (by simpa using m4) (KLaunch.allocLoc_inj m5 ho)).1 ⟨h1, h2⟩
    · cases h4
    · cases h4
    · cases h4
  · refine .inl ?_
    rcases s10 _ hpc with h3 | h3
    · exact fore_epi U.lt U.past h3
    · exact fore_la U.lt U.past h3
end World

variable (W : World k d C)
/-- **The launch's last word**: no line clears it, and all that use it are atomic with each other. -/
theorem World.safe_last : SafeBuf W 128 136 := W.safe_five (.head _)
theorem World.safe_idle : SafeBuf W 4231936 4232288 := W.safe_five (.tail _ (.head _))
theorem World.safe_halves : SafeBuf W 8426240 8426944 := W.safe_five (.tail _ (.tail _ (.head _)))
theorem World.safe_stored : SafeBuf W 16814848 16815200 := W.safe_five (.tail _ (.tail _ (.tail _ (.head _))))
theorem World.safe_cleared : SafeBuf W 21009152 21013472 := W.safe_five (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.safe_five
