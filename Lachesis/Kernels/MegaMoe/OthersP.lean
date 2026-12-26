import Kernels.MegaMoe.OthersH
import Kernels.MegaMoe.ToldP
import Kernels.MegaMoe.OwnCross
import Kernels.MegaMoe.Places

/-! # Nobody halts at the polls among the pulls -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u v : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread} {rc : Rec} {N : Nat → Nat}

namespace World
theorem pull_low (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 627 ∨ W.pc t i = 663) : wp t < 4 := by
  have g1 := role hi hp (by omega)
  have g2 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 pool_roles (W.pc t i) (by rcases hpc with h | h <;> rw [h] <;> simp)) (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [g1] at g2; simpa [blt_dec] using g2

/-- **Nothing is past the farewell while a thread halts at a poll among the pulls**: its row would be in the pool, and so its warp past this turn. -/
theorem no_aft_pull (TN : Lanes W (rowsOf C (rows k))) (h : W.Rests u i) (hpc : W.pc u i = 627 ∨ W.pc u i = 663) {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, n) j y) (hc : W.H.tcgen05 e = false) : ¬Aft W t n := fun ht => by
  obtain ⟨j0, a0, hh, -⟩ := h
  have hi := hh.lt; have hp := hh.past
  have T := W.way u
  obtain ⟨e', h15, a1, a2⟩ := at_poll TN hi hp hpc
  obtain ⟨p, f, hs⟩ : ∃ p f, Seat (rowsOf C (rows k)) (W.ρ u i 105121) p f := ⟨_, _, e', h15, a1, a2, rfl, rfl⟩
  have hw := pull_low hi hp hpc
  have hon : 0 < cnt (W.st u) 395 (i + 1) := by
    have := T.dom seat_doms.2.1 hi.le (show within _ (W.pc u i) = true by rcases hpc with h | h <;> rw [h] <;> decide) (T.pc_lt hi); rw [cnt_on]; omega
  obtain ⟨p1, -, -⟩ := (turns TN i hi hp).p hon
  obtain ⟨ua, ia, a, ya, d1, d2, d3, d4, d5⟩ := add_over TN he ht hc hs
  have hia : ia < (W.runs ua).length := by obtain ⟨_, _, _, e, hr, -⟩ := own_pos d3; cases e; exact (List.getElem?_eq_some_iff.1 hr).1
  have hpa := past_of d3
  obtain ⟨R, g, A⟩ := add_at TN hia hpa d1
  obtain ⟨rfl, -⟩ := (d2 ▸ A.seat).exp TN.each hs
  have key : u.1.val = ua.1.val ∧ wp u = wp ua ∧ cnt (W.st u) 395 (i + 1) ≤ cnt (W.st ua) 395 (ia + 1) ∧ (W.pc ua ia = 573 → cnt (W.st u) 395 (i + 1) < cnt (W.st ua) 395 (ia + 1)) := by
    have z1 := A.turn; have z2 := A.two; have z3 := A.w; have z4 := A.l; have z0 := A.z
    have z5 := W.set.cta u; have z6 := W.set.cta ua
    generalize cnt (W.st ua) 395 (ia + 1) = T1 at *
    generalize cnt (W.st u) 395 (i + 1) = T2 at *
    generalize W.ρ u i 105121 = P at *
    generalize ln ua = l at *
    clear a1 a2 hs d2 A
    have : T2 + 1 = T1 + l := by omega
    exact ⟨by omega, by omega, by omega, fun h => by have := z0 h; omega⟩
  have t1 : (cnt (W.st u) 678 i : Int) = cnt (W.st u) 395 i - 1 := by
    have := T.pot turnT hi.le (T.pc_lt hi) (a := -1) (by rcases hpc with h | h <;> rw [show (W.st u i).pc = _ from h] <;> decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
  have t2 : (cnt (W.st ua) 678 ia : Int) + (if W.pc ua ia = 573 then 1 else 0) = cnt (W.st ua) 395 ia := by
    rcases d1 with h | h
    · have := (W.way ua).pot turnT hia.le ((W.way ua).pc_lt hia) (a := -1) (by rw [show (W.st ua ia).pc = _ from h]; decide)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; rw [ite_eq_left h]; omega
    · have := (W.way ua).pot turnT hia.le ((W.way ua).pc_lt hia) (a := 0) (by rw [show (W.st ua ia).pc = _ from h]; decide)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; rw [ite_eq_right (by omega)]; omega
  have hlt : cnt (W.st u) 678 i < cnt (W.st ua) 678 ia := by
    rw [cnt_on, cnt_on, ite_eq_right (show ¬W.pc u i = 395 by omega), ite_eq_right (show ¬W.pc ua ia = 395 by omega)] at key
    obtain ⟨-, -, key, key0⟩ := key
    split at t2
    · have := key0 ‹_›; omega
    · omega
  -- so it has met its warp after this turn's wait
  have one : ∀ (st : Nat → State) (i : Nat), cntL [678] st i = cnt st 678 i := fun st i => by rw [cntL_head (by simp), cntL_none, Nat.add_zero]
  obtain ⟨i', a', j', y', g1, g2, g3, g4, -⟩ := warp_heard (L := [678]) (n := cnt (W.st u) 678 i) ⟨Fin.ext key.1, key.2.1⟩ (by decide +kernel) d3 d4 (by rw [one]; exact hlt)
  have g2 : W.pc u i' = 678 := List.mem_singleton.1 g2
  rw [one] at g3
  rcases hh.last g4 with h1 | ⟨h1, -⟩
  · have := (W.way u).cnt_mono (K := 678) (show i' + 1 ≤ i from h1)
    simp only [cnt, show (W.st u i').pc = 678 from g2, ite_true] at this; omega
  · subst h1; omega

variable (S : W.Stopped)
include S

omit S in
theorem st_one {t : Thread k} (hi : i < (W.runs t).length) (hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) {sm : Strength Wr} {w : Nat} {ad x : Src Nat} (hl : line (W.pc t i) = (none, .st sm (.sp .global) w ad [x])) : ∃ b, (W.runs t)[i].own = [[.acc b]] := by
  obtain ⟨told, pick, h⟩ := (W.nx (List.getElem?_eq_getElem hi)).step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨v, -, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨ls, h1, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨ys, h2, h⟩ := h
  have h3 := (Prod.mk.inj (Option.some.inj h)).1
  rw [List.length_singleton, Env.elems_one] at h1
  obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 h1
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h2
  obtain ⟨y, -, _, rfl, rfl⟩ := h2
  exact ⟨_, by rw [← h3]; rfl⟩

/-- What the word of a total for the pulls holds in the end, if no line past the farewell has cleared it. -/
theorem total_last {e : Nat} (he : e < 16) (hno : ∀ {w : W.E} {t : Thread k} {i j : Nat} {b : Access Loc Empty .thread} {l : Loc}, W.H.ev w = .own t (t, i) j (.acc b) → W.H.tcgen05 w = false → l ∈ exw k 17152 e → W.H.In w l → (∃ fp sm, b = ⟨fp, .write sm 0⟩) → zeroSt (W.pc t i) = true → ¬Aft W t i) :
    ∃ a, W.H.fp a = exw k 17152 e ∧ W.H.wv a = .num (4294967296 + rowsOf C (rows k) e) ∧ ∀ w l, l ∈ exw k 17152 e → W.LastW w l → w = a := by
  obtain ⟨t, i, h1, h2, h3, h4⟩ := (final_there S told_all_right he).2
  -- the store's record and event
  have rec_ : ∀ {u : Thread k} {j : Nat} (hj : j < (W.runs u).length), W.Done u j → W.pc u j = 304 → ∃ (x : W.E) (b : Access Loc Empty .thread), (W.runs u)[j].own = [[.acc b]] ∧ W.H.ev x = .own u (u, j) 0 (.acc b) := fun {u j} hj hd hpc => by
    have hr := List.getElem?_eq_getElem hj
    have hf := fine_all (told_all_right W) hr hd
    have hv : Valid (env k d u) (W.st u j) (W.runs u)[j] (W.st u (j + 1)) := by
      rcases (W.nx hr).next with h | h
      · exact h
      · rw [h.fail] at hf; cases hf
    obtain ⟨b, hb⟩ := st_one hj hv ((congrArg line hpc).trans line304.1)
    obtain ⟨x, hx⟩ := hd ((own_of hr).2 (by rw [hb]; rfl) : ownAt W.runs u j 0 0 = some (.acc b))
    exact ⟨x, b, hb, hx⟩
  obtain ⟨a, b, ha1, ha2⟩ := rec_ h1 (h2 i (Nat.lt_succ_self i)) h3
  have hr := List.getElem?_eq_getElem h1
  obtain ⟨h5, rfl⟩ := put304 W ha2 hr (valid_of_ev ha2 (by simp) hr) ⟨_, by rw [ha1]; exact .head _, .head _⟩ h3
  have h6 := (few_at h1 (h2.mono (Nat.le_succ i)) (by rw [h3]; decide)).2.2
  rw [h6, h4] at ha2 ha1
  have fa : W.H.fp a = exw k 17152 e := by simp only [Exec.fp, ha2, Ev.fp]
  have wa : W.H.Writes a := by simp [Exec.Writes, Exec.acc?, ha2, Op.writes, Op.mapR]
  refine ⟨a, fa, by simp [Exec.wv, ha2, Exec.acc?, Op.mapR], fun w l hl hw => ?_⟩
  have hi := not_init_last hw wa (by unfold Exec.In; rwa [fa]) (not_init_own ha2)
  obtain ⟨q, hq, hl'⟩ := exw_mem hl
  obtain ⟨u, j, j', x, rc, g1, g2, g3, g4, ⟨st, g5, g5'⟩, g6 | ⟨y, g6, g7, g8, g9⟩ | ⟨-, g6, -⟩⟩ := writer hw.2.1 hi hw.1 hl' (by omega)
  · exfalso
    obtain ⟨sm, k5⟩ := zero_write W g2 g3 g6.1 g5 g5'
    rcases x with ⟨fp, op⟩
    simp only at k5; subst k5
    exact hno g1 (write_ordinary g1).1 hl hw.2.1 ⟨_, _, rfl⟩ g6.1 g6.2
  · have hy := (by decide : ∀ x ∈ putL, x.2.2 ≤ 17152 ∨ 17280 ≤ x.2.1 ∨ x.1 = 304) y g6
    have hpc : W.pc u j = 304 := by omega
    obtain ⟨hu, rfl⟩ := put304 W g1 g2 g3 ⟨st, g5, g5'⟩ hpc
    have hj := (List.getElem?_eq_some_iff.1 g2).1
    have h6' := (few_at hj g4 (by rw [hpc]; decide))
    have : l ∈ gl k (bufA k + 17152 + 8 * u.2.val) 8 := by have := hw.2.1; simp only [Exec.In, Exec.fp, g1] at this; exact this
    obtain ⟨j3, k3, k4⟩ := mem_gl this
    have := KLaunch.allocLoc_inj hl' k4
    have he' : ln u = e := by omega
    obtain ⟨-, x1, k1, k2, k3⟩ := total_held W h1 (h2.mono (Nat.le_succ i)) (.inl h3)
    obtain ⟨-, x2, l1, l2, l3⟩ := total_held W hj g4 (.inl hpc)
    rw [h4] at k1 k3; rw [he'] at l1 l3
    have hxy : x1 = x2 := by
      rcases k3 x2 l1 with h | h
      · exact h.symm
      · rcases l3 x1 k1 with h' | h'
        · exact h'
        · exact (W.ha.co_cycle h h').elim
    obtain rfl := thr_ext (k2.symm.trans ((congrArg _ hxy).trans l2)) ((few_at h1 (h2.mono (Nat.le_succ i)) (by rw [h3]; decide)).1.trans h6'.1.symm) (h4.trans he'.symm)
    obtain rfl := only_once (by decide +kernel) h1 hj h3 hpc
    obtain ⟨rfl, -⟩ := rec_one g1 hr ha1
    exact own_one hr (by rw [ha1]; rfl) g1 ha2
  · omega

/-- **Nobody halts at the wait for its expert's total.** -/
theorem no_627 (hpc : W.pc t i = 627) : ¬W.Rests t i := fun h => by
  obtain ⟨j, a, hh, hat⟩ := id h
  have hi := hh.lt; have hp := hh.past
  obtain ⟨-, h64, h16⟩ := buf_room W
  have Nx := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨g1, g2⟩ := at_head W hi.le hpc (by decide) (q := 616) (by decide) (by decide)
  have h15 : W.ρ t i 105632 ≤ 15 := by
    rw [g2 105632 (by decide)]
    exact (scan_ok (told_lanes W) (i - (627 - 616)) (by omega) (hp.mono (by omega))).e (by rw [g1]; decide)
  have hva := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .disp 464 64 0) (by rw [show (W.st t i).pc = 627 from hpc]; exact adr627)
  have hadr : (Term.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.var 105632) (.lit 8))) (.lit 17152)) 64 0).eval (W.ρ t i) = bufA k + 17152 + 8 * W.ρ t i 105632 := by
    have hb := buf hi.le hp (by omega) (by rw [hpc]; decide)
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, hb, op_wide32, op_add]
    exact word_num (by omega) h64
  rw [hadr] at hva
  generalize W.ρ t i 105632 = e at *
  obtain ⟨c, z, rfl, hc⟩ := hh.spin hat ((congrArg line hpc).trans line627) (.inl rfl) hva (by omega) (by omega) (by omega) (by decide)
  obtain ⟨a, a1, a2, a3⟩ := total_last S (show e < 16 by omega) fun h1 h2 _ _ _ _ => no_aft_pull (told_lanes W) h (.inl hpc) h1 h2
  have hN : rowsOf C (rows k) e ≤ 17280 := (told_lanes W).each _ (by omega)
  have hl := (exw_at W (o := 17152) (e := e) (by omega)).1
  refine hh.number S (exw_bits W) (by intro h0; rw [show exw k 17152 e = [] from h0] at hl; cases hl) a1 a2 (by rw [hl]; omega) a3 (hc _ ?_)
  rw [op_lt, ite_eq_right (by omega)]

omit S in
theorem store_is {a : W.E} {t : Thread k} {r : Thread k × Nat} {j n : Nat} {fp : List Loc} {sm : Strength Wr} (h : W.H.ev a = .own t r j (.acc ⟨fp, .write sm n⟩)) : W.H.fp a = fp ∧ W.H.wv a = .num n ∧ W.H.Writes a ∧ ¬W.H.IsInit a :=
  ⟨by simp only [Exec.fp, h, Ev.fp], by simp [Exec.wv, h, Exec.acc?, Op.mapR], by simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR], not_init_own h⟩

/-- The word of row `s` of expert `e` in the table of rows. -/
abbrev rowW (k : KLaunch) (e s : Nat) : List Loc := gl k (bufA k + 21140224 + 4 * (17280 * e + s)) 4

/-- **Every word of the table of rows below an expert's count is written, by one record at line 335**, when all blocks have been there. -/
theorem row_there {e s : Nat} (he : e < 16) (hs : s < rowsOf C (rows k) e) : ∃ (a : W.E) (t : Thread k) (i j m : Nat), W.H.ev a = .own t (t, i) j (.acc ⟨rowW k e s, .write (.strong .relaxed .sys) (m + 1)⟩) ∧ W.pc t i = 335 ∧ m < 17280 ∧
    ∀ {b : W.E} {u : Thread k} {i' j' : Nat} {y : Ev Loc} {l : Loc}, W.H.ev b = .own u (u, i') j' y → W.pc u i' = 335 → W.H.In b l → l ∈ rowW k e s → b = a :=
  row_written (fun u hw => by
    obtain ⟨i, h1, h2, h3, -⟩ := come_364 S told_all_right (t := u) hw
    exact ⟨i, h1, h2, by omega, by omega⟩) he hs

/-- **Nobody halts at the wait for a row.** -/
theorem no_663 (hpc : W.pc t i = 663) : ¬W.Rests t i := fun h => by
  obtain ⟨j, a, hh, hat⟩ := id h
  have hi := hh.lt; have hp := hh.past
  obtain ⟨hB, h64, h16⟩ := buf_room W
  have Nx := W.nx (List.getElem?_eq_getElem hi)
  have hva := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .disp 497 64 0) (by rw [show (W.st t i).pc = 663 from hpc]; exact line663.2.1)
  obtain ⟨e, h15, s, hs, hadr⟩ := poll663 (told_all_right W) hi hp hpc
  have hN : rowsOf C (rows k) e ≤ 17280 := (told_lanes W).each _ (by omega)
  rw [hadr] at hva
  obtain ⟨c, z, rfl, hc⟩ := hh.spin hat ((congrArg line hpc).trans lines_row.2.2.2.2.2) (.inl rfl) hva (by omega) (by omega) (by omega) (by decide)
  obtain ⟨a, u, iu, ju, m, a1, a2, a3, a4⟩ := row_there S (show e < 16 by omega) hs
  obtain ⟨hlen, -⟩ := gl_at W (v := bufA k + 21140224 + 4 * (17280 * e + s)) (w := 4) (by omega) (by omega)
  obtain ⟨fa, va, wa, ia⟩ := store_is a1
  have low : ∀ {q}, q < 4 → 21140224 ≤ 21140224 + 4 * (17280 * e + s) + q ∧ 21140224 + 4 * (17280 * e + s) + q < 22246144 := by omega
  have add : ∀ {q}, bufA k + (21140224 + 4 * (17280 * e + s) + q) = bufA k + 21140224 + 4 * (17280 * e + s) + q := by omega
  revert hh hlen
  unfold rowW at *
  generalize bufA k + 21140224 + 4 * (17280 * e + s) = V at *
  generalize 21140224 + 4 * (17280 * e + s) = O at *
  intro hh hlen
  have bits : ∀ l ∈ gl k V 4, (W.H.space l).bits = 8 := fun l hl => by
    obtain ⟨j, -, h5⟩ := mem_gl hl
    obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
    obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h5
    rw [hsp]; rfl
  refine hh.number S bits (by intro h0; rw [h0] at hlen; cases hlen) fa va (by rw [hlen]; omega) (fun w l hl hw => ?_) (hc _ ?_)
  · have hi := not_init_last hw wa (by unfold Exec.In; rwa [fa]) ia
    obtain ⟨q, hq, hl'⟩ := mem_gl hl
    obtain ⟨u', j', j'', x, rc, g1, g2, g3, g4, ⟨st, g5, g5'⟩, g6 | ⟨y, g6, g7, g8, g9⟩ | ⟨g5, g6, -⟩⟩ := writer (o := O + q) hw.2.1 hi hw.1 (by rw [add]; exact hl') (by have := low hq; omega)
    · exfalso
      obtain ⟨sm, k5⟩ := zero_write W g2 g3 g6.1 g5 g5'
      rcases x with ⟨fp, op⟩
      simp only at k5; subst k5
      exact no_aft_pull (told_lanes W) h (.inr hpc) g1 (write_ordinary g1).1 g6.2
    · have hy := (by decide : ∀ x ∈ putL, x.2.2 ≤ 21140224 ∨ 22246144 ≤ x.2.1) y g6
      have := low hq; omega
    · exact a4 g1 g5 hw.2.1 hl
  · rw [op_eq, ite_eq_right (by omega)]
end World
end Lachesis.MegaMoe
