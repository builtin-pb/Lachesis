import Kernels.MegaMoeEightGpus.Told10
import Kernels.MegaMoeEightGpus.Told11
import Kernels.MegaMoeEightGpus.ToldS

/-! # Which rows the rank tells the owners: each row and place once, at a place of its own -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Finset

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem item_num {w c l : Nat} (hw : w < 16) (hc : c < 148) (hl : l < 32) : (((5 * w + 20 * c) * 6 + l) % 2 ^ 32 + 1) % 2 ^ 32 % 2 ^ (8 * 4) = 120 * c + 30 * w + l + 1 := by omega
theorem slot_inj {e r s e' r' s' q q' : Nat} (h : At.slot e r s + q = At.slot e' r' s' + q') (h1 : q < 4) (h2 : q' < 4) (h3 : s < 17280) (h4 : s' < 17280) (h5 : r < 8) (h6 : r' < 8) : e = e' ∧ r = r' ∧ s = s' := by unfold At.slot at h; omega
theorem count_inj {e r e' r' q q' : Nat} (h : At.count e r + q = At.count e' r' + q') (h1 : q < 8) (h2 : q' < 8) (h5 : r < 8) (h6 : r' < 8) : e = e' ∧ r = r' := by unfold At.count at h; omega

namespace World
theorem word_same {d o d' o' n n' : Nat} (h : wordAt d o n = wordAt d' o' n') (h0 : 0 < n) : d = d' ∧ o = o' ∧ n = n' := by
  have h1 := congrArg List.length h
  rw [word_length, word_length] at h1
  subst h1
  have h2 := congrArg (·[0]?) h
  simp only [wordAt, List.getElem?_map, List.getElem?_range h0, Option.map_some] at h2
  obtain ⟨h3, h4⟩ := Front.Loc.heap.inj (Prod.mk.inj (Option.some.inj h2)).2
  exact ⟨h3, by omega, rfl⟩

section
variable (U : W.X.Each Uses) (B : Begins W) (Kn : Experts W)
include U B Kn

/-- **A lane at line 480** has a row and place that names an expert, and its place in the rank's list for it. -/
theorem at_slot {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 480) :
    item t < 6 * k.rows ∧ ln t < 30 ∧ expertAt k C (item t) < 384 ∧ W.ρ t i 3780 < C.sent k.j k.r (expertAt k C (item t) / 48) (expertAt k C (item t) % 48) ∧
      (W.runs t)[i] = ⟨[[.acc ⟨bytesOf k (expertAt k C (item t) / 48) (At.slot (expertAt k C (item t) % 48) k.r (W.ρ t i 3780)) 4, .write (.strong .relaxed .sys) (item t + 1)⟩]], []⟩ := by
  obtain ⟨l1, l2, l3, l4, l5, h480, h476, -⟩ := slot_lines
  obtain ⟨-, -, -, -, -, h460, -, h453, -⟩ := count_tests
  obtain ⟨-, l453, -, o453, -⟩ := count_lines
  have T := W.way t
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨a, b, P⟩ := placed_at U B Kn hi hp hpc h480 (by decide)
  have hs := P.low U B Kn
  have hs2 := sent_low W (d := expertAt k C (item t) / 48) (e := expertAt k C (item t) % 48)
  obtain ⟨u, j, v, -, k2, k3, k4, k5, -, k7, k8⟩ := P.add
  have hit := P.item_
  rw [itemOf_own k8] at hit
  obtain rfl := thr_item k2 k4 P.lane hit
  clear hit
  have h3724 : W.ρ u i 3724 = expertAt k C (item u) := by
    obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc (q := 453) (by rw [h480]; decide) (by decide)
    have hx := load_expert Kn (.tail _ (.head _)) m1 (hp.mono (by omega)) m3 l453 o453 (.inr rfl) h453 (by decide) (by decide) k5
    rw [show (3724 : Nat) = ans 453 0 from rfl, m4 0 (by decide), l453]
    change ((W.st u _).regs 324).getD 0 = _
    rw [hx, Option.getD_some]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨p1, p2, p3⟩ := W.set.host.peers
  have h3652 : W.ρ u i 3652 = k.r := by
    obtain ⟨j, g1, g2, g3⟩ := T.since_dom dom444 hi.le (by rw [show (W.st u i).pc = 480 from hpc]; decide) (by rw [show (W.st u i).pc = 480 from hpc]; decide)
    have h6 := World.param p444 (i := j) (by omega) (hp j g1) (hp.mono g1.le) g2
    have h7 := T.gave (i := j) (by omega) (k := 0) (r := 316) (by rw [g2]; rfl) (by decide)
    rw [g2, h6] at h7
    have h8 := T.hold_ans (K := 444) (k := 0) (i := j + 1) (j := i) (by decide) (by decide) (by omega) hi.le fun m h7 h8 h9 => by
      have := g3 m (by omega) (by omega)
      rw [h9] at this; cases this
    change W.ρ u i (ans 444 0) = _
    rw [h8, h7]; exact p3
  have hq : expertAt k C (item u) / 48 < 8 := by omega
  have h3908 : W.ρ u i 3908 = (C.buffer k.r (expertAt k C (item u) / 48) + 2 ^ 64 - C.buffer k.r k.r) % 2 ^ 64 := by
    obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc (q := 476) (by rw [h480]; decide) (by decide)
    have h4 : W.ρ u (i - (480 - 476)) 3724 = expertAt k C (item u) := by
      rw [← h3724]
      exact (T.still' (q := 476) hi.le hpc (by decide) (by rw [h480]; decide) (by decide) (t := .var 3724) (by decide)).symm
    have N' := W.nx (List.getElem?_eq_getElem m1)
    have h6 : (W.st u (i - (480 - 476))).val (env k u) (.disp 344 64 8) = some (2 ^ 18 * (3 + 1) + 8 * (expertAt k C (item u) / 48 + 1)) := by
      rw [rd_ok N'.win N'.lt32 N'.on.2 (by rw [show (W.st u _).pc = 476 from m3]; exact l4), (no16_eval h4 k7).2]
    have h7 := param_at (v := ⟨parName 3, .param, 2 ^ 18 * 4, 592, 8, []⟩) m1 (hp _ m2) m3 l2 h6 (by decide) (by omega) (by rfl) (by show _ ≤ 592; omega) (by rfl)
    change W.ρ u i (ans 476 0) = _
    rw [m4 0 (by decide), l2]
    change ((W.st u _).regs 345).getD 0 = _
    rw [h7, Option.getD_some]
    have := p2 (expertAt k C (item u) / 48) (by omega)
    rw [ite_eq_left hq] at this; exact this
  refine ⟨k5, k4, k7, hs, ?_⟩
  have he : expertAt k C (item u) % 48 < 48 := Nat.mod_lt _ (by decide)
  have ha : (W.st u i).val (env k u) (.disp 347 64 0) = some (C.buffer k.r (expertAt k C (item u) / 48) + At.slot (expertAt k C (item u) % 48) k.r (W.ρ u i 3780)) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st u i).pc = 480 from hpc]; exact l3)]
    exact congrArg some ((slot_eval (buf_at hi.le hp (by rw [hpc]; decide) (by rw [hpc]; decide)) h3652 rfl h3908 (no16_eval h3724 k7).1).trans (tell_slot_num (W.set.buf_low W.set.gpu).1 (W.set.buf_low hq).1 he W.set.gpu (by omega)))
  have hv := rd_ok N.win N.lt32 N.on.2 (a := .reg 348) (by rw [show (W.st u i).pc = 480 from hpc]; exact l5)
  simp only [Term.eval, op_add, op_mad, op_mov, base_kept (.tail _ (.head _)) hi.le hp hpc (by decide) h480 (by decide), ln_num hi.le] at hv
  have hr := W.set.gpu
  rw [N.rec_st1 ((congrArg line hpc).trans l1) ha (W.set.bytes_buf u hq (by unfold At.slot At.size; omega) (by decide) (by decide) (by unfold At.slot; omega)) hv, item_num (W.wp_lt u) (W.set.cta u) (ln_lt u)]
  rfl

theorem ev_slot {t : Thread k} {i j : Nat} {y : Ev Loc} {a : W.E} (h : W.H.ev a = .own t (t, i) j y) (hpc : W.pc t i = 480) :
    W.H.ev a = .own t (t, i) 0 (.acc ⟨bytesOf k (expertAt k C (item t) / 48) (At.slot (expertAt k C (item t) % 48) k.r (W.ρ t i 3780)) 4, .write (.strong .relaxed .sys) (item t + 1)⟩) := by
  have hi := ev_len h
  obtain ⟨-, -, -, -, h1⟩ := at_slot U B Kn hi (past_of h) hpc
  obtain ⟨rfl, rfl⟩ := rec_one h (List.getElem?_eq_getElem hi) (by rw [h1])
  exact h

/-- **Line 480 stores a row and place of the rank**, as `slots` asks. -/
theorem slot_put_at {t : Thread k} {i j : Nat} {y : Ev Loc} {a : W.E} (h : W.H.ev a = .own t (t, i) j y) (hpc : W.pc t i = 480) :
    ∃ s : Fin 17280, s.val = W.ρ t i 3780 ∧ (W.X.letters (Run.slots C)).put (rankOfE (expertAt k C (item t)), expertOfE (expertAt k C (item t)), W.me, s) k.j a := by
  obtain ⟨h1, h2, h3, h4, -⟩ := at_slot U B Kn (ev_len h) (past_of h) hpc
  have h5 := ev_slot U B Kn h hpc
  have hd := rankOfE_val h3
  have hs := sent_low W (d := expertAt k C (item t) / 48) (e := expertAt k C (item t) % 48)
  have hf : W.H.fp a = wordAt (rankOfE (expertAt k C (item t))) (At.slot (expertOfE (expertAt k C (item t))) k.r (W.ρ t i 3780)) 4 := by rw [fp_word (by omega) h5, hd]; rfl
  refine ⟨⟨W.ρ t i 3780, by omega⟩, rfl, act_of h5 (by simp [Exec.tcgen05, h5]), item t + 1, ⟨(item t / 6, item t % 6), ?_, by dsimp only; omega⟩, _, _, _, _, h5, hf⟩
  refine mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 ?_, mem_range.2 (Nat.mod_lt _ (by decide))⟩, ?_⟩
  · show item t / 6 < (C.rows[k.j]?).getD 0
    rw [W.set.rows, Option.getD_some]; omega
  · show expertAt k C (item t) = 48 * (rankOfE (expertAt k C (item t))).val + expertAt k C (item t) % 48
    rw [hd]; omega

/-- Which line a relaxed store for all devices is of. -/
theorem put_line {a : W.E} {d o n v : Nat} (h : W.X.Act k.j W.me a) (hn : 0 < n) (hp : Exec.Puts W.H (wordAt d o n) v a) : ∃ (t : Thread k) (i j : Nat) (y : Ev Loc), W.H.ev a = .own t (t, i) j y ∧ W.H.fp a = wordAt d o n ∧
    ((∃ x ∈ turns3, W.pc t i = x.pu ∧ n = 8 ∧ d = x.of t / 48 ∧ o = At.count (x.of t % 48) k.r ∧ x.of t < 384) ∨ W.pc t i = 480 ∧ n = 4 ∧ d = expertAt k C (item t) / 48 ∧ o = At.slot (expertAt k C (item t) % 48) k.r (W.ρ t i 3780) ∧ expertAt k C (item t) < 384) := by
  obtain ⟨t, i, j, b, h4, h5⟩ := of_act h
  obtain ⟨t', r, j', fp, h6, h7⟩ := hp
  rw [h4] at h6
  obtain ⟨-, -, -, h9⟩ := Event.own.inj h6
  cases h9
  have hl : W.H.In a (none, .heap d (o + 0)) := by unfold Exec.In; rw [h7]; exact mem_word.2 ⟨0, hn, rfl⟩
  have hpc := (far_line h4 (by simp [Exec.Writes, Exec.acc?, h4, Op.writes]) hl).1 _ rfl
  refine ⟨t, i, j, _, h4, h7, ?_⟩
  have hpc : (∃ x ∈ turns3, W.pc t i = x.pu) ∨ W.pc t i = 480 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
    rcases hpc with h | h | h | h
    exacts [.inl ⟨_, .head _, h⟩, .inl ⟨_, .tail _ (.head _), h⟩, .inl ⟨_, .tail _ (.tail _ (.head _)), h⟩, .inr h]
  rcases hpc with ⟨x, hx, hpc⟩ | hpc
  · obtain ⟨-, -, h10, -⟩ := lane_low (ev_len h4) (past_of h4) hx (by rw [hpc]; simp)
    obtain ⟨r1, r2, r3⟩ := word_same (h7.symm.trans (fp_word (by omega) (ev_pu U B Kn hx h4 hpc))) hn
    exact .inl ⟨x, hx, hpc, r3, r1, r2, h10⟩
  · obtain ⟨-, -, h10, -⟩ := at_slot U B Kn (ev_len h4) (past_of h4) hpc
    obtain ⟨r1, r2, r3⟩ := word_same (h7.symm.trans (fp_word (by omega) (ev_slot U B Kn h4 hpc))) hn
    exact .inr ⟨hpc, r3, r1, r2, h10⟩

theorem count_put_is {d : Fin 8} {e : Fin 48} {a : W.E} (h : (W.X.letters (Run.counts C)).put (d, e, W.me) k.j a) : ∃ x ∈ turns3, ∃ (t : Thread k) (i j : Nat) (y : Ev Loc), W.H.ev a = .own t (t, i) j y ∧ W.pc t i = x.pu ∧ x.of t = 48 * d + e := by
  obtain ⟨h1, v, -, h2⟩ := h
  obtain ⟨t, i, j, y, h3, -, ⟨x, hx, h4, -, h5, h6, h7⟩ | ⟨-, h4, -⟩⟩ := put_line U B Kn h1 (by show 0 < 8; decide) h2
  · have h8 := (count_inj (q := 0) (q' := 0) (congrArg (· + 0) h6) (by decide) (by decide) W.set.gpu W.set.gpu).1
    have h5 : d.val = _ := h5
    have h8 : e.val = _ := h8
    exact ⟨x, hx, t, i, j, y, h3, h4, by omega⟩
  · exact absurd h4 (by show ¬8 = 4; decide)
/-- **A count is stored once** (`Posted.once`). -/
theorem count_once {d : Fin 8} {e : Fin 48} {a a' : W.E} (h : (W.X.letters (Run.counts C)).put (d, e, W.me) k.j a) (h' : (W.X.letters (Run.counts C)).put (d, e, W.me) k.j a') : a' = a := by
  obtain ⟨x, hx, t, i, j, y, h1, h2, h3⟩ := count_put_is U B Kn h
  obtain ⟨x', hx', t', i', j', y', g1, g2, g3⟩ := count_put_is U B Kn h'
  obtain ⟨rfl, rfl⟩ := last_teller U B Kn hx hx' (ev_len h1) (ev_len g1) (past_of h1) (past_of g1) (.inl h2) (.inl g2) (h3.trans g3.symm)
  obtain rfl := only_once (turn_once x hx).2.2.2.1 (by have := turn_late x hx; omega) (ev_len h1) (ev_len g1) h2 g2
  have h4 := at_pu hx (ev_len h1) (past_of h1) h2 (total_held U B Kn hx (ev_len h1) (past_of h1) (.inl h2)).1
  exact own_one (List.getElem?_eq_getElem (ev_len h1)) (by rw [h4]; rfl) (ev_pu U B Kn hx g1 g2) (ev_pu U B Kn hx h1 h2)

theorem slot_put_is {d : Fin 8} {e : Fin 48} {s : Fin 17280} {a : W.E} (h : (W.X.letters (Run.slots C)).put (d, e, W.me, s) k.j a) : ∃ (t : Thread k) (i j : Nat) (y : Ev Loc), W.H.ev a = .own t (t, i) j y ∧ W.pc t i = 480 ∧ expertAt k C (item t) = 48 * d + e ∧ W.ρ t i 3780 = s := by
  obtain ⟨h1, v, -, h2⟩ := h
  obtain ⟨t, i, j, y, h3, -, ⟨x, hx, h4, h5, -⟩ | ⟨h4, -, h5, h6, h7⟩⟩ := put_line U B Kn h1 (by show 0 < 4; decide) h2
  · exact absurd h5 (by show ¬4 = 8; decide)
  · obtain ⟨-, -, h9, h10, -⟩ := at_slot U B Kn (ev_len h3) (past_of h3) h4
    have h11 := sent_low W (d := expertAt k C (item t) / 48) (e := expertAt k C (item t) % 48)
    obtain ⟨h8, -, h12⟩ := slot_inj (q := 0) (q' := 0) (congrArg (· + 0) h6) (by decide) (by decide) s.isLt (by omega) W.set.gpu W.set.gpu
    have h5 : d.val = _ := h5
    have h8 : e.val = _ := h8
    exact ⟨t, i, j, y, h3, h4, by omega, h12.symm⟩
/-- **A place is stored once**, -/
theorem slot_once {d : Fin 8} {e : Fin 48} {s : Fin 17280} {a a' : W.E} (h : (W.X.letters (Run.slots C)).put (d, e, W.me, s) k.j a) (h' : (W.X.letters (Run.slots C)).put (d, e, W.me, s) k.j a') : a' = a := by
  obtain ⟨t, i, j, y, h1, h2, h3, h4⟩ := slot_put_is U B Kn h
  obtain ⟨t', i', j', y', g1, g2, g3, g4⟩ := slot_put_is U B Kn h'
  obtain ⟨b, c, P⟩ := placed_at U B Kn (ev_len h1) (past_of h1) h2 slot_lines.2.2.2.2.2.1 (by decide)
  obtain ⟨b', c', Q⟩ := placed_at U B Kn (ev_len g1) (past_of g1) g2 slot_lines.2.2.2.2.2.1 (by decide)
  rw [h4, ← g4] at P
  obtain rfl := P.one U B Kn Q (h3.trans g3.symm)
  obtain rfl := pass_once (.tail _ (.head _)) (ev_len h1) (ev_len g1) (past_of h1) (past_of g1) h2 g2 slot_lines.2.2.2.2.2.1 (by decide)
  obtain ⟨-, -, -, -, h5⟩ := at_slot U B Kn (ev_len h1) (past_of h1) h2
  exact own_one (List.getElem?_eq_getElem (ev_len h1)) (by rw [h5]; rfl) (ev_slot U B Kn g1 g2) (ev_slot U B Kn h1 h2)
/-- below the count (`Posted.used`). -/
theorem slot_used {d : Fin 8} {e : Fin 48} {s : Fin 17280} {a : W.E} (h : (W.X.letters (Run.slots C)).put (d, e, W.me, s) k.j a) : s.val < C.sent k.j k.r d e := by
  obtain ⟨t, i, j, y, h1, h2, h3, h4⟩ := slot_put_is U B Kn h
  obtain ⟨-, -, -, h5, -⟩ := at_slot U B Kn (ev_len h1) (past_of h1) h2
  have := e.isLt
  rw [h4, h3, show (48 * d.val + e.val) / 48 = d by omega, show (48 * d.val + e.val) % 48 = e by omega] at h5
  exact h5

/-- **A lane behind the second pass has stored its row and place**, if it names an expert. -/
theorem slot_stored {u : Thread k} {i : Nat} (hi : i ≤ (W.runs u).length) (hp : W.Past u i) (hpc : W.pc u i = 485) (hln : ln u < 30) (hr : item u < 6 * k.rows) (he : expertAt k C (item u) < 384) : ∃ j < i, W.pc u j = 480 := by
  have T := W.way u
  obtain ⟨-, -, a1, a2, a5, -, -, -, a6⟩ := edges_pass
  obtain ⟨-, ⟨t2, t2'⟩, -, ⟨t4, t4'⟩, -, -, -, h453, -, h449, -, h456⟩ := count_tests
  obtain ⟨-, l453, -, o453, -⟩ := count_lines
  obtain ⟨-, -, -, -, -, -, -, h462, ⟨b1, b2⟩⟩ := slot_lines
  obtain ⟨m, rfl⟩ := has_pred hpc (by decide) (by decide)
  have hml : m < (W.runs u).length := by omega
  have hpm : W.Past u m := hp.mono (by omega)
  have hpr := came_from W hml hpc (by decide) (by decide) (a5 485 (by decide))
  rw [a1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have h := hpr.resolve_left (not_skipped skip_tests.2.1 skip_tests.2.2 (by decide) (by decide) hml hpm hpc hr)
  obtain ⟨n1, n2, n3, -⟩ := T.at_ (q := 481) hml.le h (by decide) a6.le (by decide)
  have n2 : W.pc u (m - (484 - 481)) = 481 := n2
  obtain ⟨n, hn⟩ := has_pred n2 (by decide) (by decide)
  rw [hn] at n2
  have hnl : n < (W.runs u).length := by omega
  have hpn : W.Past u n := hp.mono (by omega)
  have hpr := came_from W hnl n2 (by decide) (by decide) (a5 481 (by decide))
  rw [a2] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h | h | h | h
  · exfalso
    exact (took_br hnl h t2 t2').1 (by rw [n2]; decide) ((none_at (.tail _ (.head _)) hnl.le hpn h (by decide) h449 (by decide)).2 ⟨hln, hr⟩)
  · exfalso
    obtain ⟨k1, k2, k3, k4⟩ := ans_seen W hnl h (q := 453) (by rw [h456]; decide) (by decide)
    have hx := load_expert Kn (.tail _ (.head _)) k1 (hpn.mono (by omega)) k3 l453 o453 (.inr rfl) h453 (by decide) (by decide) hr
    have hv : W.ρ u n 3724 = expertAt k C (item u) := by
      rw [show (3724 : Nat) = ans 453 0 from rfl, k4 0 (by decide), l453]
      change ((W.st u _).regs 324).getD 0 = _
      rw [hx, Option.getD_some]; exact Nat.mod_eq_of_lt (by omega)
    have hb := (took_br hnl h t4 t4').1 (by rw [n2]; decide)
    simp only [Term.eval, op_gt, op_cvt, hv] at hb
    rw [ite_eq_right (by omega)] at hb; exact hb rfl
  · exfalso
    obtain ⟨a, b, P⟩ := placed_at U B Kn hnl hpn h h462 (by decide)
    have h1 := P.low U B Kn
    have h2 := sent_low W (d := expertAt k C (item u) / 48) (e := expertAt k C (item u) % 48)
    have hb := (took_br hnl h b1 b2).1 (by rw [n2]; decide)
    simp only [Term.eval, op_gt] at hb
    rw [ite_eq_right (by omega)] at hb; exact hb rfl
  · exact ⟨n, by omega, h⟩

/-- **Behind the second pass each place below the count holds a row and place of the rank**: all are stored. -/
theorem slot_all (H : ∀ u : Thread k, wp u < 4 → ∃ i < (W.runs u).length, W.Past u i ∧ 485 ≤ W.pc u i ∧ W.pc u i < 1088) {d : Fin 8} {e : Fin 48} {s : Fin 17280} (hs : s.val < C.sent k.j k.r d e) : ∃ a, (W.X.letters (Run.slots C)).put (d, e, W.me, s) k.j a := by
  classical
  have hE : 48 * d.val + e.val < 384 := by have := d.isLt; have := e.isLt; omega
  have hcard : (items k C (48 * d + e)).card = C.sent k.j k.r d e := by
    have := e.isLt
    rw [items_sent W.set, show (48 * d.val + e.val) / 48 = d by omega, show (48 * d.val + e.val) % 48 = e by omega]
  let P : Nat → Nat → Prop := fun x s => ∃ (t : Thread k) (i j : Nat) (y : Ev Loc) (a : W.E), W.H.ev a = .own t (t, i) j y ∧ W.pc t i = 480 ∧ item t = x ∧ ln t < 30 ∧ W.ρ t i 3780 = s
  have h1 : ∀ x ∈ items k C (48 * d + e), ∃ s, P x s ∧ s < C.sent k.j k.r d e := fun x hx => by
    obtain ⟨g1, g2⟩ := mem_filter.1 hx
    obtain ⟨u, u1, u2, u3, u4⟩ := lane_of W (mem_range.1 g1)
    subst u4
    obtain ⟨i, i1, i2, i3, i4⟩ := H u u2
    obtain ⟨j, j1, j2⟩ : ∃ j ≤ i, W.pc u j = 485 := by
      by_cases h : W.pc u i = 485
      · exact ⟨i, le_rfl, h⟩
      · obtain ⟨j, h1, h2, -⟩ := (W.way u).since_dom dom485 i1.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact .inl ⟨by change 486 ≤ W.pc u i; omega, i4⟩) (by change W.pc u i < _; unfold tlen; omega)
        exact ⟨j, h1.le, h2⟩
    obtain ⟨n, n1, n2⟩ := slot_stored U B Kn (by omega) (i2.mono j1) j2 u3 (mem_range.1 g1) (by rw [g2]; exact hE)
    have hn : n < (W.runs u).length := by omega
    obtain ⟨-, -, -, h5, h6⟩ := at_slot U B Kn hn (i2.mono (by omega)) n2
    obtain ⟨a, ha⟩ := there hn (i2 n (by omega)) h6
    refine ⟨_, ⟨u, n, _, _, a, ha, n2, rfl, u3, rfl⟩, ?_⟩
    have := e.isLt
    rw [g2, show (48 * d.val + e.val) / 48 = d by omega, show (48 * d.val + e.val) % 48 = e by omega] at h5
    exact h5
  choose! f h3 h4 using h1
  have hinj : Set.InjOn f (items k C (48 * d + e) : Set Nat) := fun x hx x' hx' h => by
    obtain ⟨t, i, j, y, a, a1, a2, a3, a4, a5⟩ := h3 x (mem_coe.1 hx)
    obtain ⟨t', i', j', y', a', b1, b2, b3, b4, b5⟩ := h3 x' (mem_coe.1 hx')
    obtain ⟨_, _, P⟩ := placed_at U B Kn (ev_len a1) (past_of a1) a2 slot_lines.2.2.2.2.2.1 (by decide)
    obtain ⟨_, _, Q⟩ := placed_at U B Kn (ev_len b1) (past_of b1) b2 slot_lines.2.2.2.2.2.1 (by decide)
    rw [a5, h, ← b5] at P
    rw [← a3, ← b3, P.one U B Kn Q (by rw [a3, b3, (mem_filter.1 (mem_coe.1 hx)).2, (mem_filter.1 (mem_coe.1 hx')).2])]
  have himg : (items k C (48 * d + e)).image f = range (C.sent k.j k.r d e) := eq_of_subset_of_card_le (fun x hx => by
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hx; exact mem_range.2 (h4 r hr)) (by rw [card_image_of_injOn hinj, card_range, hcard])
  obtain ⟨x, hx, hxs⟩ := mem_image.1 (himg ▸ mem_range.2 hs)
  obtain ⟨t, i, j, y, a, a1, a2, a3, a4, a5⟩ := h3 x hx
  obtain ⟨s', hs', hput⟩ := slot_put_at U B Kn a1 a2
  obtain rfl : s' = s := Fin.ext (hs'.trans (a5.trans hxs))
  rw [a3, (mem_filter.1 hx).2, ofE_eq.1, ofE_eq.2] at hput
  exact ⟨a, hput⟩
end
end World
end Lachesis.MegaMoeEightGpus
